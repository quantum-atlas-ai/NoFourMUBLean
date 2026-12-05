import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_04.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_6.r suffix2557 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_6.r ([0, 2210286660364937626, 2939522354350098138, 13, 3200836685456319382, 2669627433638176322, 3263843099791066078, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_2_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_6.l suffix2566 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_2_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_6.r suffix2566 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_2_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_6.l suffix2566 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_2_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_6.r suffix2566 = some suffix2567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_6.r ([3574798181914095718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2567
  | decide +kernel

theorem ok_root_2_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_6.l suffix2567 = some suffix2567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2567
  | decide +kernel

theorem ok_root_2_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_6.r suffix2567 = some suffix2567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2567
  | decide +kernel

theorem ok_root_2_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_6.l suffix2567 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_6.l ([2256123098765416202] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_2_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_6.r suffix2568 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_6.r ([0, 3309130273579823110, 2048958392046711446, 3165077018337087494, 2832320200940974142, 3538804569258922006, 2850307979519480318, 3529779992239493126, 3165146537440719238, 3601596183110643718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_6.l suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_6.r suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_6.l suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_6.r suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_6.l suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_6.r suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_6.l suffix2578 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_2_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_6.r suffix2578 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_6.r ([0, 17, 3601665848134103398, 13, 3799762890755698694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_2_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_6.l suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_2_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_6.r suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_2_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_4.v).add T5_6.v) T1_7 T2_4 T3_2 T4_4 T5_6 suffix2260 = some suffix2583 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_2 T4_4 T5_6 suffix2261 = some suffix2583
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
            · exact ok_root_2_4_6_b0
            · exact ok_root_2_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
            · exact ok_root_2_4_6_b2
            · exact ok_root_2_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_2_4_6_b4
            · exact ok_root_2_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_2_4_6_b6
            · exact ok_root_2_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_2_4_6_b8
            · exact ok_root_2_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_2_4_6_b10
            · exact ok_root_2_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
            · exact ok_root_2_4_6_b12
            · exact ok_root_2_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_2_4_6_b14
            · exact ok_root_2_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_2_4_6_b16
            · exact ok_root_2_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
            · exact ok_root_2_4_6_b18
            · exact ok_root_2_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2568)
            · exact ok_root_2_4_6_b20
            · exact ok_root_2_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b22
            · exact ok_root_2_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b24
            · exact ok_root_2_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b26
            · exact ok_root_2_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b28
            · exact ok_root_2_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_2_4_6_b30
            · exact ok_root_2_4_6_b31

theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_7.l suffix2584 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_7.l ([1909518231884427270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_7.r suffix2585 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_7.r ([3574231349528268806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_7.l suffix2586 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_7.r suffix2586 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_2_4_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix2587 = some suffix2620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2620
  | decide +kernel

theorem ok_root_2_4_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix2620 = some suffix2621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r ([3727300874518695942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2621
  | decide +kernel

theorem ok_root_2_4_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix2621 = some suffix2622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l ([3020811447584121462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2622
  | decide +kernel

theorem ok_root_2_4_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix2622 = some suffix2623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r ([3574494717090639950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2623
  | decide +kernel

theorem ok_root_2_4_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix2623 = some suffix2656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2656
  | decide +kernel

theorem ok_root_2_4_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix2656 = some suffix2689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2689
  | decide +kernel

theorem ok_root_2_4_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix2689 = some suffix2722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l ([0, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 219, 859, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2722
  | decide +kernel

theorem ok_root_2_4_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix2722 = some suffix2755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r ([0, 219, 859, 859, 859, 219, 859, 859, 859, 219, 3754401431137796102, 859, 859, 219, 859, 859, 859, 219, 3574231486833004550, 859, 859, 219, 219, 859, 859, 219, 219, 859, 3565461327074963462, 219, 219, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix2755
  | decide +kernel

theorem ok_root_2_4_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix2755 = some suffix2756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l ([3416868730295673462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2756
  | decide +kernel

theorem ok_root_2_4_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix2756 = some suffix2757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r ([3844508384790233174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2757
  | decide +kernel

theorem ok_root_2_4_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix2757 = some suffix2758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l ([3101704717146456982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2758
  | decide +kernel

theorem ok_root_2_4_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix2758 = some suffix2759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r ([3484352355832332742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2759
  | decide +kernel

theorem ok_root_2_4_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix2759 = some suffix2792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2792
  | decide +kernel

theorem ok_root_2_4_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix2792 = some suffix2793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r ([4168407055686516742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2793
  | decide +kernel

theorem ok_root_2_4_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix2793 = some suffix2794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l ([3029655919209874442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2794
  | decide +kernel

theorem ok_root_2_4_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix2794 = some suffix2795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r ([3601340393069642142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2795
  | decide +kernel

theorem ok_root_2_4_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix2795 = some suffix2796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l ([3502472736535719942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2796
  | decide +kernel

theorem ok_root_2_4_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix2796 = some suffix2797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r ([3610225185312083974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2797
  | decide +kernel

theorem ok_root_2_4_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix2797 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l ([3372127402698559574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_2_4_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix2798 = some suffix2799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r ([3574433496358432774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2799
  | decide +kernel

theorem ok_root_2_4_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix2799 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_2_4_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix2832 = some suffix2833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r ([3673055995387637766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2833
  | decide +kernel

theorem ok_root_2_4_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix2833 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l ([3264146701853249542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_2_4_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix2834 = some suffix2835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r ([3547306602941198342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2835
  | decide +kernel

theorem ok_root_2_4_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix2835 = some suffix2836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l ([3655647471229571150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2836
  | decide +kernel

theorem ok_root_2_4_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix2836 = some suffix2837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r ([3727423942419386374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2837
  | decide +kernel

theorem ok_root_2_4_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix2837 = some suffix2838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l ([3353941480500646342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2838
  | decide +kernel

theorem ok_root_2_4_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix2838 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r ([3673573908808921142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_2_4_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix2839 = some suffix2872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2872
  | decide +kernel

theorem ok_root_2_4_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix2872 = some suffix2873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r ([3835264300469006342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2873
  | decide +kernel

theorem ok_root_2_4_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix2873 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l ([3353985460865200542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix2874 = some suffix2875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r ([3727520476070916102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2875
  | decide +kernel

theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_7.l suffix2586 = some suffix2875 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_4.l T5_7.l suffix2587 = some suffix2875
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2795)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
            · exact ok_root_2_4_7_b4_b0
            · exact ok_root_2_4_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2622)
            · exact ok_root_2_4_7_b4_b2
            · exact ok_root_2_4_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
            · exact ok_root_2_4_7_b4_b4
            · exact ok_root_2_4_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2722)
            · exact ok_root_2_4_7_b4_b6
            · exact ok_root_2_4_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_2_4_7_b4_b8
            · exact ok_root_2_4_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2758)
            · exact ok_root_2_4_7_b4_b10
            · exact ok_root_2_4_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2792)
            · exact ok_root_2_4_7_b4_b12
            · exact ok_root_2_4_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2794)
            · exact ok_root_2_4_7_b4_b14
            · exact ok_root_2_4_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
            · exact ok_root_2_4_7_b4_b16
            · exact ok_root_2_4_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2798)
            · exact ok_root_2_4_7_b4_b18
            · exact ok_root_2_4_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_2_4_7_b4_b20
            · exact ok_root_2_4_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_2_4_7_b4_b22
            · exact ok_root_2_4_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_2_4_7_b4_b24
            · exact ok_root_2_4_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_2_4_7_b4_b26
            · exact ok_root_2_4_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_2_4_7_b4_b28
            · exact ok_root_2_4_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
            · exact ok_root_2_4_7_b4_b30
            · exact ok_root_2_4_7_b4_b31

theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_7.r suffix2875 = some suffix2889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_7.r ([0, 3736053330564141062, 3673275219586486278, 3888815387234570246, 3736114757119447046, 3717898331887939590, 4051050089151381510, 3889351012916523014, 1, 1, 3619100580526641158, 1, 3790043852496236550, 3727274554783092742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2889
  | decide +kernel

theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_7.l suffix2889 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_7.l ([0, 3245811109045801438, 2399552193267045450, 3173815087541768622, 2795609475823817550, 13, 3191679952595346190, 2822925742394274278, 3426051945351589894, 2993759063293063974, 3434935905007358294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_7.r suffix2900 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_7.r ([3601190859128009150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_7.l suffix2901 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_7.r suffix2901 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_7.l suffix2901 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_7.r suffix2901 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_7.l suffix2901 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_7.l ([0, 3538202037669938250, 3997340501277090278, 13, 3493218817699054374, 3538465920062915038, 3736501158423560622, 4015530915797106694, 3344819932095070990, 3664452360395006294, 3592341989974524750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_7.r suffix2912 = some suffix2913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_7.r ([3790210102224646598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2913
  | decide +kernel

theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_7.l suffix2913 = some suffix2914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_7.l ([3209368895335728594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2914
  | decide +kernel

theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_7.r suffix2914 = some suffix2915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_7.r ([3425515289229448166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2915
  | decide +kernel

theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_7.l suffix2915 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_7.l ([3646464865258803206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_7.r suffix2916 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_7.l suffix2916 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_7.r suffix2916 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_7.l suffix2916 = some suffix2930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_7.l ([0, 3520373129190035462, 3502271078644183046, 1, 3371982910813384710, 3529257286171398150, 3646535096530563078, 1, 3682432201061027846, 3700209354242404358, 3601674790096990214, 3664417673861902342, 3655358110013558790, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2930
  | decide +kernel

theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_7.r suffix2930 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_7.r ([3637123843815010310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_7.l suffix2931 = some suffix2932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_7.l ([3637483538702700998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2932
  | decide +kernel

theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_7.r suffix2932 = some suffix2933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_7.r ([3835501365391888390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2933
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
