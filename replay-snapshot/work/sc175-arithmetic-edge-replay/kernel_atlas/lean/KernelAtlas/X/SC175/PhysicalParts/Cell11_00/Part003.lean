import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_00.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_8_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_2.r suffix2393 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_2.r ([0, 8247550999858502, 8274393732484058, 21, 7796096632597558, 7760440572726614, 7839931119209518, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_2_8_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_2.l suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_2_8_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_2.r suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_2_8_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_2.l suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_2_8_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_2.r suffix2402 = some suffix2403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_2.r ([97429026719710366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2403
  | decide +kernel

theorem ok_root_2_8_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_2.l suffix2403 = some suffix2403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2403
  | decide +kernel

theorem ok_root_2_8_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_2.r suffix2403 = some suffix2403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2403
  | decide +kernel

theorem ok_root_2_8_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_2.l suffix2403 = some suffix2404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_2.l ([591136068931858430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2404
  | decide +kernel

theorem ok_root_2_8_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_2.r suffix2404 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_2.r ([0, 619389418585509014, 1014374162453147646, 1006083560675388638, 366704681401290422, 160470651179592878, 6715263305478030, 430343701453016222, 7154973358574990, 889455750977424322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_2.l suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_2.r suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_2.l suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_2.r suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_2.l suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_2.r suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_2.l suffix2414 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_2_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_2.r suffix2414 = some suffix2419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_2.r ([0, 1, 7523932449102974, 21, 484545020497632218] ++ tail) = some tail from by
      intro tail
      rfl) suffix2419
  | decide +kernel

theorem ok_root_2_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_2.l suffix2419 = some suffix2419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2419
  | decide +kernel

theorem ok_root_2_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_2.r suffix2419 = some suffix2419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2419
  | decide +kernel

theorem ok_root_2_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_8.v).add T5_2.v) T1_11 T2_0 T3_2 T4_8 T5_2 suffix2118 = some suffix2419 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_2 T4_8 T5_2 suffix2119 = some suffix2419
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_2_8_2_b0
            · exact ok_root_2_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_2_8_2_b2
            · exact ok_root_2_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
            · exact ok_root_2_8_2_b4
            · exact ok_root_2_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
            · exact ok_root_2_8_2_b6
            · exact ok_root_2_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_2_8_2_b8
            · exact ok_root_2_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_2_8_2_b10
            · exact ok_root_2_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
            · exact ok_root_2_8_2_b12
            · exact ok_root_2_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_2_8_2_b14
            · exact ok_root_2_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_2_8_2_b16
            · exact ok_root_2_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
            · exact ok_root_2_8_2_b18
            · exact ok_root_2_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_2_8_2_b20
            · exact ok_root_2_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b22
            · exact ok_root_2_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b24
            · exact ok_root_2_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b26
            · exact ok_root_2_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b28
            · exact ok_root_2_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
            · exact ok_root_2_8_2_b30
            · exact ok_root_2_8_2_b31

theorem ok_root_2_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_3.l suffix2420 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_3.l ([0, 7849353614904282, 296000672077322930, 331792069073836946, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_2_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_3.r suffix2425 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_3.r ([611068039708858922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_2_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_3.l suffix2426 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_2_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_3.r suffix2426 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_2_8_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix2427 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l ([0, 1011, 1011, 1011, 1011, 199, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 199, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 199, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 199, 1011, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_2_8_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix2460 = some suffix2461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r ([503104656515471874] ++ tail) = some tail from by
      intro tail
      rfl) suffix2461
  | decide +kernel

theorem ok_root_2_8_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix2461 = some suffix2462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l ([7708659453324342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2462
  | decide +kernel

theorem ok_root_2_8_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix2462 = some suffix2463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r ([7814448189332282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2463
  | decide +kernel

theorem ok_root_2_8_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix2463 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_2_8_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix2496 = some suffix2529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r ([0, 1011, 1011, 479, 479, 199, 479, 199, 479, 199, 1011, 1011, 1011, 199, 479, 199, 479, 1011, 1011, 1011, 1011, 199, 1011, 199, 479, 199, 1011, 1011, 1011, 199, 199, 199, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix2529
  | decide +kernel

theorem ok_root_2_8_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix2529 = some suffix2562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l ([0, 1011, 1011, 1011, 1011, 199, 199, 7339374443810518, 479, 199, 1011, 7761075850202414, 1011, 199, 199, 7681962653060542, 479, 1011, 1011, 1011, 1011, 199, 199, 1011, 1011, 199, 1011, 1011, 1011, 199, 199, 199, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix2562
  | decide +kernel

theorem ok_root_2_8_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix2562 = some suffix2563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r ([241834597534472866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2563
  | decide +kernel

theorem ok_root_2_8_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix2563 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l ([7994068595313522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_2_8_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix2564 = some suffix2565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r ([26044003085777562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2565
  | decide +kernel

theorem ok_root_2_8_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix2565 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l ([7831452853586890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_2_8_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix2566 = some suffix2567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r ([7875690513795874] ++ tail) = some tail from by
      intro tail
      rfl) suffix2567
  | decide +kernel

theorem ok_root_2_8_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix2567 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_2_8_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix2600 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r ([278298212747999546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_2_8_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix2601 = some suffix2602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l ([7857772530543570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2602
  | decide +kernel

theorem ok_root_2_8_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix2602 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r ([7932865051433666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_2_8_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix2603 = some suffix2604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l ([538773002698877786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2604
  | decide +kernel

theorem ok_root_2_8_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix2604 = some suffix2605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r ([836036871895226914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2605
  | decide +kernel

theorem ok_root_2_8_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix2605 = some suffix2606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l ([34528345906343014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2606
  | decide +kernel

theorem ok_root_2_8_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix2606 = some suffix2607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r ([457848955484535522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2607
  | decide +kernel

theorem ok_root_2_8_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix2607 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 1011, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 1011, 411, 1011, 1011, 199, 199, 199, 199, 199, 1011, 1011, 1011, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_8_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix2640 = some suffix2641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r ([1151069003615213914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2641
  | decide +kernel

theorem ok_root_2_8_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix2641 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l ([277344734302424206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_2_8_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix2642 = some suffix2643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r ([718820351029566082] ++ tail) = some tail from by
      intro tail
      rfl) suffix2643
  | decide +kernel

theorem ok_root_2_8_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix2643 = some suffix2644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l ([79766317312367546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2644
  | decide +kernel

theorem ok_root_2_8_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix2644 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r ([484984713479625354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_2_8_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix2645 = some suffix2646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l ([7673504894659578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2646
  | decide +kernel

theorem ok_root_2_8_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix2646 = some suffix2647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r ([97789614994078546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2647
  | decide +kernel

theorem ok_root_2_8_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix2647 = some suffix2680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 1011, 199, 199, 199, 199, 199, 493991848309856970, 7691174054702182, 268855920420805498, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix2680
  | decide +kernel

theorem ok_root_2_8_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix2680 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r ([746087921571076530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_2_8_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix2681 = some suffix2682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l ([7576868063382566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2682
  | decide +kernel

theorem ok_root_2_8_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix2682 = some suffix2683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r ([286826475904178914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2683
  | decide +kernel

theorem ok_root_2_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.r T4_8.l T5_3.l suffix2426 = some suffix2683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_2.r T4_8.l T5_3.l suffix2427 = some suffix2683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2603)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_2_8_3_b4_b0
            · exact ok_root_2_8_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_2_8_3_b4_b2
            · exact ok_root_2_8_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_2_8_3_b4_b4
            · exact ok_root_2_8_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2562)
            · exact ok_root_2_8_3_b4_b6
            · exact ok_root_2_8_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2564)
            · exact ok_root_2_8_3_b4_b8
            · exact ok_root_2_8_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_2_8_3_b4_b10
            · exact ok_root_2_8_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_2_8_3_b4_b12
            · exact ok_root_2_8_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
            · exact ok_root_2_8_3_b4_b14
            · exact ok_root_2_8_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
            · exact ok_root_2_8_3_b4_b16
            · exact ok_root_2_8_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
            · exact ok_root_2_8_3_b4_b18
            · exact ok_root_2_8_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_2_8_3_b4_b20
            · exact ok_root_2_8_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
            · exact ok_root_2_8_3_b4_b22
            · exact ok_root_2_8_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2644)
            · exact ok_root_2_8_3_b4_b24
            · exact ok_root_2_8_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2646)
            · exact ok_root_2_8_3_b4_b26
            · exact ok_root_2_8_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
            · exact ok_root_2_8_3_b4_b28
            · exact ok_root_2_8_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2682)
            · exact ok_root_2_8_3_b4_b30
            · exact ok_root_2_8_3_b4_b31

theorem ok_root_2_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_8.l T5_3.r suffix2683 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_8.l T5_3.r ([0, 827267098432723226, 449035218736781834, 1142431102828648394, 701113695516948794, 971276879421184130, 746430827465226306, 260068657851562434, 9, 9, 962067395796638090, 9, 998263121014675706, 629038431983540722] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_2_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_3.l suffix2697 = some suffix2708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_3.l ([0, 7735197871893386, 7462545411501326, 7612258660830130, 7559388049255430, 21, 7770163502566234, 7234284383751494, 232563704467426210, 7532819323014230, 7638535128386458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2708
  | decide +kernel

theorem ok_root_2_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_3.r suffix2708 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_3.r ([7629979612387850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_2_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_3.l suffix2709 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_2_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_3.r suffix2709 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_2_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_3.l suffix2709 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_2_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_3.r suffix2709 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_2_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_3.l suffix2709 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_3.l ([0, 8301236527889066, 8336884069022130, 21, 8011626581052090, 7840342899481514, 7915023698746178, 296079626461379130, 7769940122487730, 7831761395530530, 8037748547124002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_2_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_3.r suffix2720 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_3.r ([7788008555469266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_2_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_3.l suffix2721 = some suffix2722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_3.l ([7506118195161714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2722
  | decide +kernel

theorem ok_root_2_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_3.r suffix2722 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_3.r ([7568029565995562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_2_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_3.l suffix2723 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_3.l ([655910418856901346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_2_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_3.r suffix2724 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_2_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_3.l suffix2724 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_2_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_3.r suffix2724 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_2_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_3.l suffix2724 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_3.l ([0, 889789890843118338, 1200177771346651826, 9, 781475093425269690, 997849962340432498, 538790491805793090, 9, 799779427997301458, 1016031289048988138, 340553149522643922, 655848975054764714, 1069793095500004010, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_2_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_3.r suffix2738 = some suffix2739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_3.r ([1079108115060857258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2739
  | decide +kernel

theorem ok_root_2_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_3.l suffix2739 = some suffix2740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_3.l ([7348453037390674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2740
  | decide +kernel

theorem ok_root_2_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_3.r suffix2740 = some suffix2741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_3.r ([403770661483493970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2741
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
