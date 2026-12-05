import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_10.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_1_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix3025 = some suffix3058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r ([0, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 91, 91, 635, 1039, 91, 91, 635, 635, 1039, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix3058
  | decide +kernel

theorem ok_root_8_1_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l suffix3058 = some suffix3091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 91, 1039, 1039, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3091
  | decide +kernel

theorem ok_root_8_1_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r suffix3091 = some suffix3122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.l T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 1039, 1039, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3122
  | decide +kernel

theorem ok_root_8_1_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l suffix3122 = some suffix3155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.l ([0, 91, 91, 1039, 1039, 91, 91, 635, 91, 91, 91, 1039, 1039, 91, 91, 91, 91, 1039, 1039, 1039, 1039, 635, 91, 635, 635, 1039, 1039, 1039, 1039, 91, 91, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix3155
  | decide +kernel

theorem ok_root_8_1_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r suffix3155 = some suffix3187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.r.r T5_2.r.r ([0, 91, 1039, 1039, 1039, 91, 91, 91, 1039, 91, 91, 1039, 1039, 91, 91, 91, 91, 1039, 1039, 1039, 1039, 91, 1039, 1039, 1039, 1039, 1039, 1039, 91, 91, 91, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix3187
  | decide +kernel

theorem ok_root_8_1_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l suffix3187 = some suffix3220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3220
  | decide +kernel

theorem ok_root_8_1_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r suffix3220 = some suffix3253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.l T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3253
  | decide +kernel

theorem ok_root_8_1_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l suffix3253 = some suffix3286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 635, 635, 91, 91, 635, 91, 91, 91, 635, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3286
  | decide +kernel

theorem ok_root_8_1_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r suffix3286 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.r.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 635, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.r T4_1.r T5_2.r suffix2279 = some suffix3319 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_8.r T4_1.r T5_2.r suffix2280 = some suffix3319
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_8_1_2_b7_b0
            · exact ok_root_8_1_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2379)
            · exact ok_root_8_1_2_b7_b2
            · exact ok_root_8_1_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
            · exact ok_root_8_1_2_b7_b4
            · exact ok_root_8_1_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_8_1_2_b7_b6
            · exact ok_root_8_1_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
            · exact ok_root_8_1_2_b7_b8
            · exact ok_root_8_1_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_8_1_2_b7_b10
            · exact ok_root_8_1_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
            · exact ok_root_8_1_2_b7_b12
            · exact ok_root_8_1_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_8_1_2_b7_b14
            · exact ok_root_8_1_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_8_1_2_b7_b16
            · exact ok_root_8_1_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_8_1_2_b7_b18
            · exact ok_root_8_1_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2959)
            · exact ok_root_8_1_2_b7_b20
            · exact ok_root_8_1_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_8_1_2_b7_b22
            · exact ok_root_8_1_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
            · exact ok_root_8_1_2_b7_b24
            · exact ok_root_8_1_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
            · exact ok_root_8_1_2_b7_b26
            · exact ok_root_8_1_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
            · exact ok_root_8_1_2_b7_b28
            · exact ok_root_8_1_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_8_1_2_b7_b30
            · exact ok_root_8_1_2_b7_b31

theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_2.l suffix3319 = some suffix3320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_2.l ([2659800592752298794] ++ tail) = some tail from by
      intro tail
      rfl) suffix3320
  | decide +kernel

theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_2.r suffix3320 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_1.l T5_2.r ([0, 1515737453898615950, 2146540146770128054, 2568903361076993174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_2.l suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_2.l ([2948444204887075506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_2.r suffix3325 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.l T4_1.r T5_2.r ([0, 2930579494576938230, 3627855208081529714, 3755164304546995430, 3853350994800810506, 2210003768946928426, 2578895421918284186, 3021077917247470362] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_2.l suffix3333 = some suffix3340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_2.l ([0, 9, 1813677870638099678, 1016373980193729846, 1516528196032408958, 9, 926556988444757102] ++ tail) = some tail from by
      intro tail
      rfl) suffix3340
  | decide +kernel

theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_2.r suffix3340 = some suffix3494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_1.l T5_2.r ([0, 1060874011793395014, 1113800877340109918, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 502392636836236886, 672289784485473542, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1858467928494067190, 1974990636046917478, 953060067691777598, 555917472903671742, 1525298287322164894, 1488601799199743998, 998272028775975906, 727291753524513426, 7163838255197206, 6355036521974466, 385817792674884782, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 13, 91, 91, 91, 91, 91, 845307777846078774, 259409723967794678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3494
  | decide +kernel

theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_1.r T5_2.l suffix3494 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.r T3_8.r T4_1.r T5_2.l ([0, 2354404091311410478, 3021367320733687222, 2138380636620639726, 2922525193946422966, 1858938064204737530, 2435723868222589966, 1516778773014514822, 2183689191519071422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_8_1_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix3504 = some suffix3532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3532
  | decide +kernel

theorem ok_root_8_1_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix3532 = some suffix3560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3560
  | decide +kernel

theorem ok_root_8_1_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix3560 = some suffix3561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.l ([3638219895688142294] ++ tail) = some tail from by
      intro tail
      rfl) suffix3561
  | decide +kernel

theorem ok_root_8_1_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix3561 = some suffix3575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3575
  | decide +kernel

theorem ok_root_8_1_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix3575 = some suffix3608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3608
  | decide +kernel

theorem ok_root_8_1_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix3608 = some suffix3641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3641
  | decide +kernel

theorem ok_root_8_1_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix3641 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_8_1_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix3670 = some suffix3700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3700
  | decide +kernel

theorem ok_root_8_1_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix3700 = some suffix3701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.l ([2498304153064726134] ++ tail) = some tail from by
      intro tail
      rfl) suffix3701
  | decide +kernel

theorem ok_root_8_1_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix3701 = some suffix3702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.r ([2966204032504307382] ++ tail) = some tail from by
      intro tail
      rfl) suffix3702
  | decide +kernel

theorem ok_root_8_1_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix3702 = some suffix3702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3702
  | decide +kernel

theorem ok_root_8_1_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix3702 = some suffix3703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3703
  | decide +kernel

theorem ok_root_8_1_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix3703 = some suffix3704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.l ([2237231568090251062] ++ tail) = some tail from by
      intro tail
      rfl) suffix3704
  | decide +kernel

theorem ok_root_8_1_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix3704 = some suffix3705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.r ([2633007908605927406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3705
  | decide +kernel

theorem ok_root_8_1_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix3705 = some suffix3706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.l ([3084382668641640446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3706
  | decide +kernel

theorem ok_root_8_1_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix3706 = some suffix3707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.r ([3272650181820030270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3707
  | decide +kernel

theorem ok_root_8_1_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.l suffix3707 = some suffix3729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3729
  | decide +kernel

theorem ok_root_8_1_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.r suffix3729 = some suffix3748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.l T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3748
  | decide +kernel

theorem ok_root_8_1_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.l suffix3748 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.l ([0, 91, 91, 1039, 91, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 1039, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_8_1_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.r suffix3765 = some suffix3784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.l T4_1.r.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3784
  | decide +kernel

theorem ok_root_8_1_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.l suffix3784 = some suffix3817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3817
  | decide +kernel

theorem ok_root_8_1_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.r suffix3817 = some suffix3850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.l T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3850
  | decide +kernel

theorem ok_root_8_1_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.l suffix3850 = some suffix3883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 635, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3883
  | decide +kernel

theorem ok_root_8_1_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.r suffix3883 = some suffix3916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.l T3_8.r.r T4_1.r.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3916
  | decide +kernel

theorem ok_root_8_1_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.l suffix3916 = some suffix3917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.l ([1867774040292887774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3917
  | decide +kernel

theorem ok_root_8_1_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.r suffix3917 = some suffix3918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.l T5_2.r.r ([1894558817854852390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3918
  | decide +kernel

theorem ok_root_8_1_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.l suffix3918 = some suffix3919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.l ([2516613083251666222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3919
  | decide +kernel

theorem ok_root_8_1_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.r suffix3919 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.l T4_1.r.r T5_2.r.r ([3030006389750676878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_8_1_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.l suffix3920 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.l ([1498579991558647150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_8_1_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.r suffix3921 = some suffix3938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.l T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3938
  | decide +kernel

theorem ok_root_8_1_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.l suffix3938 = some suffix3939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.l ([2237530497814269390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3939
  | decide +kernel

theorem ok_root_8_1_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.r suffix3939 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.r.r T3_8.r.r T4_1.r.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.r T3_8.r T4_1.r T5_2.r suffix3503 = some suffix3957 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.r T3_8.r T4_1.r T5_2.r suffix3504 = some suffix3957
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3707)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
            · exact ok_root_8_1_2_b15_b0
            · exact ok_root_8_1_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
            · exact ok_root_8_1_2_b15_b2
            · exact ok_root_8_1_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_1_2_b15_b4
            · exact ok_root_8_1_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_8_1_2_b15_b6
            · exact ok_root_8_1_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_8_1_2_b15_b8
            · exact ok_root_8_1_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_8_1_2_b15_b10
            · exact ok_root_8_1_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3704)
            · exact ok_root_8_1_2_b15_b12
            · exact ok_root_8_1_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
            · exact ok_root_8_1_2_b15_b14
            · exact ok_root_8_1_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_8_1_2_b15_b16
            · exact ok_root_8_1_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3765)
            · exact ok_root_8_1_2_b15_b18
            · exact ok_root_8_1_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_8_1_2_b15_b20
            · exact ok_root_8_1_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
            · exact ok_root_8_1_2_b15_b22
            · exact ok_root_8_1_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_8_1_2_b15_b24
            · exact ok_root_8_1_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
            · exact ok_root_8_1_2_b15_b26
            · exact ok_root_8_1_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_8_1_2_b15_b28
            · exact ok_root_8_1_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3939)
            · exact ok_root_8_1_2_b15_b30
            · exact ok_root_8_1_2_b15_b31

theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_2.l suffix3957 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_2.l ([2110906924830492386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_2.r suffix3958 = some suffix3959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_1.l T5_2.r ([1804443712554061934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3959
  | decide +kernel

theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_2.l suffix3959 = some suffix3965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_2.l ([0, 9, 1697064139843892442, 2607168500139525850, 2940760663014482502, 2462772197863860306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3965
  | decide +kernel

theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_2.r suffix3965 = some suffix3970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.l T4_1.r T5_2.r ([0, 1840392641371844614, 3011565116092612614, 1570633947760363082, 2796223863768351866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3970
  | decide +kernel

theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_2.l suffix3970 = some suffix3977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_2.l ([0, 503372735489341762, 7577117239580474, 7787617982052762, 7224956387112962, 467146262600350226, 7655964223470170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3977
  | decide +kernel

theorem ok_root_8_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_2.r suffix3977 = some suffix3985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.l T3_8.r T4_1.l T5_2.r ([0, 15722807153390582, 6512885861397962, 59584732458873486, 7304747651930146, 186587120376763666, 7066918719895722, 6319715403617890] ++ tail) = some tail from by
      intro tail
      rfl) suffix3985
  | decide +kernel

theorem ok_root_8_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_1.r T5_2.l suffix3985 = some suffix4127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.l T3_8.r T4_1.r T5_2.l ([0, 1273830761051543658, 1674454001774391698, 2175077721962219330, 0, 1616288930425653410, 1039, 3021912403867559810, 1039, 1219998585856133306, 1039, 2805739467260987282, 1039, 1039, 1039, 2391057032978172642, 1039, 1372901045090822954, 1039, 2219972963566799634, 1039, 584745271778736170, 367970400522466254, 1896013072325019266, 2129619961104527366, 980929874253007546, 1039, 1715350349652765290, 1039, 368791859414784306, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 1103, 1103, 1103, 635, 1103, 1103, 635, 635, 7207475702257914, 6829381598615410, 7506448107403482, 6996472914204322, 5, 6750182535853962, 7321678907898050, 6873250495346410, 7207510020020522, 7897813504711426, 7488924582025546, 7400912204274218, 1103, 7699880272411290, 7339348294220074, 1580760445775689738, 0, 1985970003404386842, 635, 2553537686424397746, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 8231880406825034, 160523274281809042, 1382602663374616210, 1498975258839814150, 7849156399487058, 7180916166210874, 765609428668610210, 1088712234974048678, 629640410304498394, 35112895250913626, 1409131980450695834, 1152585303164119202, 233323746175335170, 635, 1062398798198426322, 635, 9, 1219524026329491842, 2075532672236841466, 2039592042306578642, 962994408652614378, 485542874544446018, 1643389203400657570, 0, 635, 635, 635, 635, 635, 635, 635, 635, 9, 635, 635, 635, 635, 635, 635, 635, 935841067061275602, 629570093099838282, 17, 1039, 665633962821618666, 635, 1237828171922263034, 635, 926798700614274070, 1435889824272935998, 917809050595855446, 635, 635, 413503375439557674, 1562747455923916958, 8293195527796746, 7743758254634442, 837667202885473898, 774159832935559910, 1634198033517037458, 8082449979914522, 828238383811868714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4127
  | decide +kernel

theorem ok_root_8_1_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l suffix4128 = some suffix4150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.l ([0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 6882252495042418, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix4150
  | decide +kernel

theorem ok_root_8_1_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r suffix4150 = some suffix4151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.l T5_2.r.r ([1785179455286874118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4151
  | decide +kernel

theorem ok_root_8_1_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l suffix4151 = some suffix4173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.l ([0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix4173
  | decide +kernel

theorem ok_root_8_1_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r suffix4173 = some suffix4180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.l T4_1.r.r T5_2.r.r ([0, 1039, 1039, 1039, 1039, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix4180
  | decide +kernel

theorem ok_root_8_1_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l suffix4180 = some suffix4213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.l ([0, 1103, 1039, 1039, 1039, 1103, 1103, 635, 1039, 1039, 1039, 635, 1039, 1103, 1103, 635, 635, 6372191448593794, 32839902244631334, 33367435453133766, 1039, 6336947005617634, 5827040427037646, 6301762793149562, 284935748191253022, 6820637011605394, 6363455443129762, 1039, 1039, 6767817604421546, 6345811759355386, 6882132386961226, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix4213
  | decide +kernel

theorem ok_root_8_1_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r suffix4213 = some suffix4240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.l T5_2.r.r ([0, 1039, 1039, 1039, 464433521562218750, 986578270981754886, 1039, 1039, 1039, 1039, 1039, 1039, 14566233856799478, 410311350166745294, 1039, 1039, 1039, 257575741548392934, 653725237384310798, 1, 5809611407856446, 1039, 1039, 5844709855335398, 203506286547956182, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix4240
  | decide +kernel

theorem ok_root_8_1_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l suffix4240 = some suffix4273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.l ([0, 635, 1039, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 1039, 1039, 1039, 1039, 456705388553695790, 1039, 1785486240942387206, 1039, 1039, 1039, 1039, 1039, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix4273
  | decide +kernel

theorem ok_root_8_1_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r suffix4273 = some suffix4298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.l T2_10.l.l T3_8.r.r T4_1.r.r T5_2.r.r ([0, 1039, 1039, 1039, 1039, 1039, 635, 1039, 1039, 1039, 635, 1039, 635, 1039, 635, 635, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 635, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix4298
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
