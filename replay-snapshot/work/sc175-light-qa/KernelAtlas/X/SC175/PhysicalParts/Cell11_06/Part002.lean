import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_06.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_0_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.r suffix2394 = some suffix2395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.r ([374603620105134038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2395
  | decide +kernel

theorem ok_root_7_0_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_9.l suffix2120 = some suffix2395 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.r T4_0.l T5_9.l suffix2121 = some suffix2395
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
            · exact ok_root_7_0_9_b4_b0
            · exact ok_root_7_0_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
            · exact ok_root_7_0_9_b4_b2
            · exact ok_root_7_0_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
            · exact ok_root_7_0_9_b4_b4
            · exact ok_root_7_0_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
            · exact ok_root_7_0_9_b4_b6
            · exact ok_root_7_0_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
            · exact ok_root_7_0_9_b4_b8
            · exact ok_root_7_0_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
            · exact ok_root_7_0_9_b4_b10
            · exact ok_root_7_0_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
            · exact ok_root_7_0_9_b4_b12
            · exact ok_root_7_0_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2350)
            · exact ok_root_7_0_9_b4_b14
            · exact ok_root_7_0_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_7_0_9_b4_b16
            · exact ok_root_7_0_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_7_0_9_b4_b18
            · exact ok_root_7_0_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
            · exact ok_root_7_0_9_b4_b20
            · exact ok_root_7_0_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2388)
            · exact ok_root_7_0_9_b4_b22
            · exact ok_root_7_0_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2390)
            · exact ok_root_7_0_9_b4_b24
            · exact ok_root_7_0_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_7_0_9_b4_b26
            · exact ok_root_7_0_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
            · exact ok_root_7_0_9_b4_b28
            · exact ok_root_7_0_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2394)
            · exact ok_root_7_0_9_b4_b30
            · exact ok_root_7_0_9_b4_b31

theorem ok_root_7_0_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_9.r suffix2395 = some suffix2581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_9.r ([0, 583137148400565278, 1217678348335733998, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 823, 5, 639, 639, 823, 639, 639, 639, 823, 639, 639, 639, 639, 639, 639, 639, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 5, 639, 5, 639, 639, 5, 639, 639, 639, 639, 639, 572287426751512574, 1198023831951732734, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 823, 823, 639, 639, 823, 823, 639, 823, 639, 639, 639, 823, 823, 639, 639, 1864495824246287902, 1254402036568841302, 0, 639, 639, 75, 639, 639, 639, 639, 639, 639, 639, 75, 75, 639, 639, 639, 639, 592953450648566314, 781990268600490602, 639, 639, 823, 639, 639, 639, 1259, 971167841186986626, 75, 75, 1259, 852921963590794558, 639, 639, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 1014061990214021110, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 823, 639, 639, 639, 823, 639, 639, 639, 823, 823, 639, 639, 823, 779769256801693646, 639, 639, 823, 823, 639, 2026624788229058446, 439241708341738378, 618972423278033634, 1226553606639745970, 482048265805848470, 1157429880052256590, 1308278106715683714, 1740386176355990474, 1022990024841277302, 1504734447338843966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2581
  | decide +kernel

theorem ok_root_7_0_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l suffix2582 = some suffix2615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2615
  | decide +kernel

theorem ok_root_7_0_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r suffix2615 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 75, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_7_0_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l suffix2648 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_7_0_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r suffix2681 = some suffix2714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 75, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2714
  | decide +kernel

theorem ok_root_7_0_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l suffix2714 = some suffix2745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 823, 823, 1927547206912888310, 823, 99, 99, 99, 99, 823, 823, 99, 99, 99, 99, 99, 99, 823, 99, 99, 99, 99, 99, 823, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2745
  | decide +kernel

theorem ok_root_7_0_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r suffix2745 = some suffix2778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r ([0, 99, 639, 99, 99, 823, 639, 823, 639, 99, 99, 99, 99, 823, 639, 99, 639, 99, 823, 99, 99, 823, 823, 823, 823, 99, 99, 99, 99, 823, 823, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2778
  | decide +kernel

theorem ok_root_7_0_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l suffix2778 = some suffix2801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2801
  | decide +kernel

theorem ok_root_7_0_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r suffix2801 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 2332871370785123662, 823, 2558051558202809606, 17, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2053647953470950806, 99, 2287835357306481982, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_7_0_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l suffix2834 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 75, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_7_0_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r suffix2867 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r ([0, 75, 75, 75, 75, 99, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 99, 99, 99, 75, 75, 75, 75, 75, 99, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_7_0_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l suffix2900 = some suffix2933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l ([0, 99, 75, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2933
  | decide +kernel

theorem ok_root_7_0_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r suffix2933 = some suffix2966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r ([0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 99, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix2966
  | decide +kernel

theorem ok_root_7_0_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l suffix2966 = some suffix2999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 823, 99, 99, 99, 99, 99, 99, 99, 875, 823, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 875, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix2999
  | decide +kernel

theorem ok_root_7_0_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r suffix2999 = some suffix3032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r ([0, 99, 99, 99, 99, 823, 639, 99, 99, 99, 99, 99, 75, 823, 639, 99, 99, 99, 99, 99, 99, 99, 823, 99, 99, 99, 99, 99, 75, 99, 823, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3032
  | decide +kernel

theorem ok_root_7_0_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l suffix3032 = some suffix3065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3065
  | decide +kernel

theorem ok_root_7_0_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r suffix3065 = some suffix3098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3098
  | decide +kernel

theorem ok_root_7_0_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l suffix3098 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_7_0_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r suffix3126 = some suffix3159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 475746112624392210, 99, 99, 99, 6104865851628606, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3159
  | decide +kernel

theorem ok_root_7_0_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l suffix3159 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_7_0_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r suffix3183 = some suffix3216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3216
  | decide +kernel

theorem ok_root_7_0_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l suffix3216 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l ([130979730679467398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_7_0_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r suffix3217 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r ([0, 99, 823, 99, 99, 823, 823, 823, 823, 99, 99, 99, 99, 823, 823, 99, 99, 5221116686900934, 4992263825694558, 99, 373971134698196790, 860193159394029406, 99, 86127236883963806, 99, 99, 823, 99, 905229022557278110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_7_0_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l suffix3246 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_7_0_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r suffix3256 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 99, 1684352535053004302, 1963575969505185174, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1252006661772709534, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_7_0_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l suffix3285 = some suffix3318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3318
  | decide +kernel

theorem ok_root_7_0_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r suffix3318 = some suffix3351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r ([0, 99, 99, 99, 75, 99, 99, 99, 99, 99, 75, 75, 75, 99, 99, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3351
  | decide +kernel

theorem ok_root_7_0_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l suffix3351 = some suffix3384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3384
  | decide +kernel

theorem ok_root_7_0_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r suffix3384 = some suffix3417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r ([0, 75, 75, 99, 75, 99, 75, 99, 75, 75, 75, 75, 75, 75, 75, 75, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 75, 99, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix3417
  | decide +kernel

theorem ok_root_7_0_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l suffix3417 = some suffix3441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 875, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3441
  | decide +kernel

theorem ok_root_7_0_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r suffix3441 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r ([0, 99, 99, 99, 99, 99, 823, 99, 99, 99, 99, 99, 99, 99, 823, 99, 99, 99, 99, 99, 99, 527234096266170366, 823, 99, 99, 99, 99, 99, 99, 626374740443590654, 725401121353011198, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel

theorem ok_root_7_0_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l suffix3474 = some suffix3494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3494
  | decide +kernel

theorem ok_root_7_0_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r suffix3494 = some suffix3527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix3527
  | decide +kernel

theorem ok_root_7_0_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_9.l suffix2581 = some suffix3527 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.r T4_0.r T5_9.l suffix2582 = some suffix3527
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
            · exact ok_root_7_0_9_b6_b0
            · exact ok_root_7_0_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_7_0_9_b6_b2
            · exact ok_root_7_0_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
            · exact ok_root_7_0_9_b6_b4
            · exact ok_root_7_0_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_7_0_9_b6_b6
            · exact ok_root_7_0_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
            · exact ok_root_7_0_9_b6_b8
            · exact ok_root_7_0_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_7_0_9_b6_b10
            · exact ok_root_7_0_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
            · exact ok_root_7_0_9_b6_b12
            · exact ok_root_7_0_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
            · exact ok_root_7_0_9_b6_b14
            · exact ok_root_7_0_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
            · exact ok_root_7_0_9_b6_b16
            · exact ok_root_7_0_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_7_0_9_b6_b18
            · exact ok_root_7_0_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_7_0_9_b6_b20
            · exact ok_root_7_0_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
            · exact ok_root_7_0_9_b6_b22
            · exact ok_root_7_0_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
            · exact ok_root_7_0_9_b6_b24
            · exact ok_root_7_0_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
            · exact ok_root_7_0_9_b6_b26
            · exact ok_root_7_0_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
            · exact ok_root_7_0_9_b6_b28
            · exact ok_root_7_0_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
            · exact ok_root_7_0_9_b6_b30
            · exact ok_root_7_0_9_b6_b31

theorem ok_root_7_0_9_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l suffix3528 = some suffix3561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l ([0, 639, 639, 639, 639, 639, 639, 639, 639, 75, 639, 75, 75, 639, 639, 99, 639, 639, 639, 99, 639, 639, 639, 639, 639, 99, 639, 75, 75, 639, 639, 99, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3561
  | decide +kernel

theorem ok_root_7_0_9_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r suffix3561 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r ([0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_7_0_9_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l suffix3594 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l ([0, 99, 639, 1235, 639, 639, 639, 639, 639, 75, 75, 75, 75, 75, 639, 99, 639, 99, 639, 99, 1235, 99, 639, 99, 1235, 75, 75, 75, 75, 99, 639, 99, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_0_9_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r suffix3627 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r ([0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 1235, 1235, 639, 639, 639, 17, 639, 639, 639, 4607874893750195506, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_7_0_9_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l suffix3654 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l ([0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 99, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_7_0_9_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r suffix3687 = some suffix3713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r ([0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3713
  | decide +kernel

theorem ok_root_7_0_9_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l suffix3713 = some suffix3745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l ([0, 639, 639, 639, 639, 639, 639, 17, 99, 639, 99, 639, 639, 639, 639, 639, 639, 639, 2440957890615561390, 639, 17, 639, 17, 17, 99, 639, 99, 639, 639, 639, 99, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3745
  | decide +kernel

theorem ok_root_7_0_9_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r suffix3745 = some suffix3759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r ([0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3759
  | decide +kernel

theorem ok_root_7_0_9_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l suffix3759 = some suffix3792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l ([0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 639, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix3792
  | decide +kernel

theorem ok_root_7_0_9_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.r suffix3792 = some suffix3824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.r ([0, 75, 639, 75, 639, 639, 639, 75, 639, 75, 75, 75, 75, 639, 75, 75, 639, 639, 75, 639, 639, 639, 75, 639, 75, 639, 75, 75, 75, 639, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix3824
  | decide +kernel

theorem ok_root_7_0_9_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.l suffix3824 = some suffix3857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.l ([0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix3857
  | decide +kernel

theorem ok_root_7_0_9_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.r suffix3857 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.r ([0, 75, 75, 75, 75, 639, 75, 639, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 639, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_7_0_9_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.l suffix3888 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.l ([0, 639, 639, 99, 639, 639, 639, 639, 639, 639, 639, 75, 75, 639, 639, 639, 639, 639, 639, 99, 639, 639, 639, 639, 639, 639, 639, 75, 75, 639, 639, 99, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_7_0_9_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.r suffix3921 = some suffix3954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.r ([0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 75, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 75, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix3954
  | decide +kernel

theorem ok_root_7_0_9_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.l suffix3954 = some suffix3987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.l ([0, 75, 75, 75, 75, 639, 639, 99, 639, 75, 75, 75, 75, 99, 639, 99, 75, 75, 75, 75, 75, 99, 639, 99, 639, 75, 75, 75, 75, 99, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix3987
  | decide +kernel

theorem ok_root_7_0_9_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.r suffix3987 = some suffix4019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.r ([0, 639, 639, 639, 639, 639, 639, 639, 75, 75, 75, 75, 639, 639, 639, 639, 639, 639, 75, 639, 639, 639, 639, 639, 75, 75, 75, 75, 639, 639, 75, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix4019
  | decide +kernel

theorem ok_root_7_0_9_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l suffix4019 = some suffix4052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l ([0, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 99, 1235, 823, 639, 99, 639, 1235, 1235, 1235, 1235, 5919941865651398, 77775062672784718, 1235, 1235, 628885782869833906, 727876919260870906, 99, 1235, 159191699493305582, 375258928457161982, 99, 1235] ++ tail) = some tail from by
      intro tail
      rfl) suffix4052
  | decide +kernel

theorem ok_root_7_0_9_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r suffix4052 = some suffix4082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r ([0, 1235, 5, 1235, 1235, 419059125846638398, 5, 1235, 1369099612168416766, 925718531880778170, 1051564131779279474, 1235, 3833307464946677406, 639, 639, 639, 639, 5, 1235, 5, 5, 1235, 5, 5, 1235, 1069745733348882762, 582310162098429214, 5, 1235, 824805252916583942] ++ tail) = some tail from by
      intro tail
      rfl) suffix4082
  | decide +kernel

theorem ok_root_7_0_9_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l suffix4082 = some suffix4115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l ([0, 99, 1235, 99, 1235, 99, 1235, 99, 1235, 99, 1235, 99, 1235, 99, 639, 99, 99, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 99, 1235, 99, 1235, 99, 1235, 99, 1235] ++ tail) = some tail from by
      intro tail
      rfl) suffix4115
  | decide +kernel

theorem ok_root_7_0_9_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r suffix4115 = some suffix4148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r ([0, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 639, 639, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235, 1235] ++ tail) = some tail from by
      intro tail
      rfl) suffix4148
  | decide +kernel

theorem ok_root_7_0_9_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l suffix4148 = some suffix4181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l ([0, 823, 905228825005821774, 1215977667260911238, 1235, 823, 823, 823, 17, 823, 639, 99, 639, 823, 639, 823, 639, 212061081071476582, 410105106876473198, 563025553434496822, 770120784695594790, 635056819322654670, 824164057524817822, 1040337170199867158, 17, 266183235278692254, 446230446170333094, 626154924076306294, 788196541141430142, 823, 851220676494323678, 1067358630575451998, 1215977443989712670] ++ tail) = some tail from by
      intro tail
      rfl) suffix4181
  | decide +kernel

theorem ok_root_7_0_9_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r suffix4181 = some suffix4182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r ([1801445455367228758] ++ tail) = some tail from by
      intro tail
      rfl) suffix4182
  | decide +kernel

theorem ok_root_7_0_9_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l suffix4182 = some suffix4215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l ([0, 1235, 1235, 2026626407229697286, 1235, 1783431726829972958, 17, 17, 17, 99, 639, 99, 1235, 99, 639, 99, 17, 1067358836658531926, 1235, 1513215646209543542, 1235, 1387114667731709542, 17, 17, 17, 99, 1235, 99, 1235, 1432150569549647518, 1549244168417635942, 99, 1819460455129501142] ++ tail) = some tail from by
      intro tail
      rfl) suffix4215
  | decide +kernel

theorem ok_root_7_0_9_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r suffix4215 = some suffix4241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r ([0, 1235, 17, 1235, 17, 639, 639, 639, 639, 639, 639, 639, 1235, 17, 1235, 17, 17, 17, 1235, 17, 1235, 1235, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4241
  | decide +kernel

theorem ok_root_7_0_9_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l suffix4241 = some suffix4274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l ([0, 75, 908020689523407266, 75, 75, 99, 639, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 683007911298857258, 800022259455465826, 99, 953144724053555370, 438582001981340854, 627662817553087678, 99, 681301393045732678, 845146216642484610, 1007205434450016674, 75, 75, 672901123865558150, 843993929198525574, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix4274
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
