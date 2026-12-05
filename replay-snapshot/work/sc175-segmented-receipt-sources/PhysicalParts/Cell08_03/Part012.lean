import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_03.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_0.r suffix12245 = some suffix12502 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_9.l T4_11.r T5_0.r suffix12246 = some suffix12502
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12294)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12254)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12247)
            · exact ok_root_9_11_0_b27_b0
            · exact ok_root_9_11_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12249)
            · exact ok_root_9_11_0_b27_b2
            · exact ok_root_9_11_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12251)
            · exact ok_root_9_11_0_b27_b4
            · exact ok_root_9_11_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12253)
            · exact ok_root_9_11_0_b27_b6
            · exact ok_root_9_11_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
            · exact ok_root_9_11_0_b27_b8
            · exact ok_root_9_11_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12257)
            · exact ok_root_9_11_0_b27_b10
            · exact ok_root_9_11_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12291)
            · exact ok_root_9_11_0_b27_b12
            · exact ok_root_9_11_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12293)
            · exact ok_root_9_11_0_b27_b14
            · exact ok_root_9_11_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
            · exact ok_root_9_11_0_b27_b16
            · exact ok_root_9_11_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12297)
            · exact ok_root_9_11_0_b27_b18
            · exact ok_root_9_11_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12331)
            · exact ok_root_9_11_0_b27_b20
            · exact ok_root_9_11_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
            · exact ok_root_9_11_0_b27_b22
            · exact ok_root_9_11_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12367)
            · exact ok_root_9_11_0_b27_b24
            · exact ok_root_9_11_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
            · exact ok_root_9_11_0_b27_b26
            · exact ok_root_9_11_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
            · exact ok_root_9_11_0_b27_b28
            · exact ok_root_9_11_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
            · exact ok_root_9_11_0_b27_b30
            · exact ok_root_9_11_0_b27_b31

theorem ok_root_9_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_0.l suffix12502 = some suffix12502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12502
  | decide +kernel

theorem ok_root_9_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_0.r suffix12502 = some suffix12502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12502
  | decide +kernel

theorem ok_root_9_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_0.l suffix12502 = some suffix12503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_0.l ([655910418856901346] ++ tail) = some tail from by
      intro tail
      rfl) suffix12503
  | decide +kernel

theorem ok_root_9_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_0.r suffix12503 = some suffix12508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_0.r ([0, 9, 296000672077322930, 331792069073836946, 7849353614904282] ++ tail) = some tail from by
      intro tail
      rfl) suffix12508
  | decide +kernel

theorem ok_root_9_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_11.v).add T5_0.v) T1_8 T2_3 T3_9 T4_11 T5_0 suffix12182 = some suffix12508 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_9 T4_11 T5_0 suffix12183 = some suffix12508
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12205)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12184)
            · exact ok_root_9_11_0_b0
            · exact ok_root_9_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12186)
            · exact ok_root_9_11_0_b2
            · exact ok_root_9_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
            · exact ok_root_9_11_0_b4
            · exact ok_root_9_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
            · exact ok_root_9_11_0_b6
            · exact ok_root_9_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12188)
            · exact ok_root_9_11_0_b8
            · exact ok_root_9_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12190)
            · exact ok_root_9_11_0_b10
            · exact ok_root_9_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
            · exact ok_root_9_11_0_b12
            · exact ok_root_9_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
            · exact ok_root_9_11_0_b14
            · exact ok_root_9_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12206)
            · exact ok_root_9_11_0_b16
            · exact ok_root_9_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12208)
            · exact ok_root_9_11_0_b18
            · exact ok_root_9_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
            · exact ok_root_9_11_0_b20
            · exact ok_root_9_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
            · exact ok_root_9_11_0_b22
            · exact ok_root_9_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12220)
            · exact ok_root_9_11_0_b24
            · exact ok_root_9_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
            · exact ok_root_9_11_0_b26
            · exact ok_root_9_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
            · exact ok_root_9_11_0_b28
            · exact ok_root_9_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
            · exact ok_root_9_11_0_b30
            · exact ok_root_9_11_0_b31

theorem ok_root_9_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_1.l suffix12509 = some suffix12509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12509
  | decide +kernel

theorem ok_root_9_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_1.r suffix12509 = some suffix12509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12509
  | decide +kernel

theorem ok_root_9_11_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_1.l suffix12509 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_1.l ([0, 269040947612014914, 21, 7898002793359946, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_1.r suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.l T4_11.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_1.l suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_1.r suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_1.l suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_1.r suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_9.r T4_11.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_1.l suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_1.r suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_9_11_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_1.l suffix12514 = some suffix12524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_1.l ([0, 728390319849445322, 8258131531733298, 251250600366700722, 8627361481627562, 17072224426252786, 260890383880263338, 872817361206089250, 801620762736718734, 512450355027957866] ++ tail) = some tail from by
      intro tail
      rfl) suffix12524
  | decide +kernel

theorem ok_root_9_11_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_1.r suffix12524 = some suffix12525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.l T4_11.r T5_1.r ([153120233131045774] ++ tail) = some tail from by
      intro tail
      rfl) suffix12525
  | decide +kernel

theorem ok_root_9_11_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_1.l suffix12525 = some suffix12525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12525
  | decide +kernel

theorem ok_root_9_11_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_1.r suffix12525 = some suffix12525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12525
  | decide +kernel

theorem ok_root_9_11_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_1.l suffix12525 = some suffix12526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_1.l ([8029892380924402] ++ tail) = some tail from by
      intro tail
      rfl) suffix12526
  | decide +kernel

theorem ok_root_9_11_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_1.r suffix12526 = some suffix12526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_9.r T4_11.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12526
  | decide +kernel

theorem ok_root_9_11_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_1.l suffix12526 = some suffix12526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12526
  | decide +kernel

theorem ok_root_9_11_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_1.r suffix12526 = some suffix12526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12526
  | decide +kernel

theorem ok_root_9_11_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_1.l suffix12526 = some suffix12535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_1.l ([0, 21, 21, 7822931730516826, 8073097045469962, 7849242624797530, 21, 7743475644198102, 8055102037552302] ++ tail) = some tail from by
      intro tail
      rfl) suffix12535
  | decide +kernel

theorem ok_root_9_11_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_1.r suffix12535 = some suffix12536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.l T4_11.r T5_1.r ([7923538717166042] ++ tail) = some tail from by
      intro tail
      rfl) suffix12536
  | decide +kernel

theorem ok_root_9_11_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_1.l suffix12536 = some suffix12536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12536
  | decide +kernel

theorem ok_root_9_11_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_1.r suffix12536 = some suffix12536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12536
  | decide +kernel

theorem ok_root_9_11_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_1.l suffix12536 = some suffix12536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12536
  | decide +kernel

theorem ok_root_9_11_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_1.r suffix12536 = some suffix12536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_9.r T4_11.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12536
  | decide +kernel

theorem ok_root_9_11_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_1.l suffix12536 = some suffix12539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_1.l ([0, 8898726797473930, 8915671281756634] ++ tail) = some tail from by
      intro tail
      rfl) suffix12539
  | decide +kernel

theorem ok_root_9_11_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_1.r suffix12539 = some suffix12539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12539
  | decide +kernel

theorem ok_root_9_11_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.l suffix12540 = some suffix12541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.l ([8240067595078186] ++ tail) = some tail from by
      intro tail
      rfl) suffix12541
  | decide +kernel

theorem ok_root_9_11_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.r suffix12541 = some suffix12542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.r ([8670175069669762] ++ tail) = some tail from by
      intro tail
      rfl) suffix12542
  | decide +kernel

theorem ok_root_9_11_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.l suffix12542 = some suffix12575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.l ([0, 8108709518588586, 8328165586881114, 215, 215, 8073465159461610, 17, 215, 215, 215, 215, 215, 215, 8222981301238330, 17, 215, 215, 8055701518347130, 307, 215, 215, 8038100784294786, 17, 7924017653263290, 215, 8284288008133250, 307, 215, 215, 8187565436775146, 8433358269680282, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix12575
  | decide +kernel

theorem ok_root_9_11_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.r suffix12575 = some suffix12595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.r ([0, 307, 215, 17, 215, 17, 215, 215, 215, 307, 215, 307, 17, 307, 307, 215, 215, 17, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix12595
  | decide +kernel

theorem ok_root_9_11_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.l suffix12595 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.l ([8055564272454354] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_9_11_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.r suffix12596 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_9_11_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.l suffix12596 = some suffix12597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.l ([8020697409219282] ++ tail) = some tail from by
      intro tail
      rfl) suffix12597
  | decide +kernel

theorem ok_root_9_11_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.r suffix12597 = some suffix12598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix12598
  | decide +kernel

theorem ok_root_9_11_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.l suffix12598 = some suffix12599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.l ([8925595580422106] ++ tail) = some tail from by
      intro tail
      rfl) suffix12599
  | decide +kernel

theorem ok_root_9_11_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.r suffix12599 = some suffix12600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.r ([774615371397379650] ++ tail) = some tail from by
      intro tail
      rfl) suffix12600
  | decide +kernel

theorem ok_root_9_11_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.l suffix12600 = some suffix12633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.l ([0, 215, 215, 215, 215, 215467608621226258, 215, 215, 215, 891077560719373778, 215, 215, 215, 539761785775585170, 17, 215, 215, 8653525986482394, 215, 215, 215, 8407364423457266, 8776122262362458, 215, 215, 594156301240497746, 927738294609655066, 215, 215, 71774229283821658, 324256408041846602, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix12633
  | decide +kernel

theorem ok_root_9_11_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.r suffix12633 = some suffix12656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.r ([0, 215, 215, 215, 215, 17, 215, 215, 215, 307, 307, 215, 215, 17, 215, 215, 1391608245444260994, 17, 215, 215, 17, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix12656
  | decide +kernel

theorem ok_root_9_11_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.l suffix12656 = some suffix12657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.l ([8380770329786858] ++ tail) = some tail from by
      intro tail
      rfl) suffix12657
  | decide +kernel

theorem ok_root_9_11_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.r suffix12657 = some suffix12657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12657
  | decide +kernel

theorem ok_root_9_11_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.l suffix12657 = some suffix12658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.l ([8372394657175970] ++ tail) = some tail from by
      intro tail
      rfl) suffix12658
  | decide +kernel

theorem ok_root_9_11_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.r suffix12658 = some suffix12659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.r ([9004554673977466] ++ tail) = some tail from by
      intro tail
      rfl) suffix12659
  | decide +kernel

theorem ok_root_9_11_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.l suffix12659 = some suffix12660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.l ([8230791291325306] ++ tail) = some tail from by
      intro tail
      rfl) suffix12660
  | decide +kernel

theorem ok_root_9_11_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.r suffix12660 = some suffix12661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.l T5_1.l.r ([8739861903108882] ++ tail) = some tail from by
      intro tail
      rfl) suffix12661
  | decide +kernel

theorem ok_root_9_11_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.l suffix12661 = some suffix12694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.l ([0, 307, 307, 7778788148571406, 307, 21, 21, 7857875634580638, 8072925095701630, 8222423923583906, 307, 215, 215, 8134566018067386, 8406695636519802, 7985350054505486, 215, 7932119281651102, 307, 7655437429386926, 307, 21, 21, 7769752036068798, 8011138291133870, 87, 87, 87, 87, 8090362738420910, 8380024484637838, 7897175000206686, 8239544660520246] ++ tail) = some tail from by
      intro tail
      rfl) suffix12694
  | decide +kernel

theorem ok_root_9_11_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.r suffix12694 = some suffix12717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.l T4_11.r.r T5_1.l.r ([0, 307, 307, 307, 8309913279130718, 307, 307, 215, 307, 17, 215, 307, 307, 307, 307, 21, 307, 307, 307, 307, 21, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix12717
  | decide +kernel

theorem ok_root_9_11_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.l suffix12717 = some suffix12718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix12718
  | decide +kernel

theorem ok_root_9_11_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.r suffix12718 = some suffix12718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12718
  | decide +kernel

theorem ok_root_9_11_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.l suffix12718 = some suffix12719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.l ([7976365448227834] ++ tail) = some tail from by
      intro tail
      rfl) suffix12719
  | decide +kernel

theorem ok_root_9_11_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.r suffix12719 = some suffix12720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_9.l.r T4_11.r.r T5_1.l.r ([8336241554557890] ++ tail) = some tail from by
      intro tail
      rfl) suffix12720
  | decide +kernel

theorem ok_root_9_11_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.l suffix12720 = some suffix12721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.l ([8942364268562882] ++ tail) = some tail from by
      intro tail
      rfl) suffix12721
  | decide +kernel

theorem ok_root_9_11_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.r suffix12721 = some suffix12722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.l T5_1.l.r ([972614799217534986] ++ tail) = some tail from by
      intro tail
      rfl) suffix12722
  | decide +kernel

theorem ok_root_9_11_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.l suffix12722 = some suffix12755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.l ([0, 87, 307, 87, 215, 8363092453755618, 8766957434964586, 215, 215, 87, 963766555579160146, 87, 87, 8741049333062002, 333263152721565794, 215, 215, 87, 87, 87, 87, 8318820546849794, 8748970832686002, 87, 8626074604694598, 87, 87, 87, 87, 87, 351277075285920186, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix12755
  | decide +kernel

theorem ok_root_9_11_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.r suffix12755 = some suffix12788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.l T4_11.r.r T5_1.l.r ([0, 307, 307, 215, 215, 243190821550623162, 17, 215, 215, 1517550353844528586, 307, 215, 215, 837665551624783746, 17, 215, 215, 87, 307, 87, 307, 270211990555642618, 17, 252197643711302538, 307, 87, 307, 87, 307, 909687549677775026, 1499201704265050114, 215, 1643255319807027178] ++ tail) = some tail from by
      intro tail
      rfl) suffix12788
  | decide +kernel

theorem ok_root_9_11_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.l suffix12788 = some suffix12789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.l ([8389051751844602] ++ tail) = some tail from by
      intro tail
      rfl) suffix12789
  | decide +kernel

theorem ok_root_9_11_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.r suffix12789 = some suffix12789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12789
  | decide +kernel

theorem ok_root_9_11_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.l suffix12789 = some suffix12820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.l ([0, 8231279915739954, 8512197012163298, 8134797535538010, 215, 8152183823125346, 8082021044456314, 17, 8459814932970074, 8863688462227906, 8363384016935522, 215, 8301614166158034, 17, 8231494286867162, 8547570006567530, 8195872670485510, 8494330476211146, 8064197412039790, 8406575620402222, 8116819443747842, 8029064529300550, 8274857378933782, 8433143726648138, 8863319723641562, 8292706680441762, 8793148447197986, 8275002972040074, 8573469342583610, 8178486294981570, 8520873047190378] ++ tail) = some tail from by
      intro tail
      rfl) suffix12820
  | decide +kernel

theorem ok_root_9_11_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.r suffix12820 = some suffix12821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_9.l.r T4_11.r.r T5_1.l.r ([117090109394102866] ++ tail) = some tail from by
      intro tail
      rfl) suffix12821
  | decide +kernel

theorem ok_root_9_11_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_1.l suffix12539 = some suffix12821 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_9.l T4_11.r T5_1.l suffix12540 = some suffix12821
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12659)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12541)
            · exact ok_root_9_11_1_b26_b0
            · exact ok_root_9_11_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12575)
            · exact ok_root_9_11_1_b26_b2
            · exact ok_root_9_11_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_9_11_1_b26_b4
            · exact ok_root_9_11_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12597)
            · exact ok_root_9_11_1_b26_b6
            · exact ok_root_9_11_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12599)
            · exact ok_root_9_11_1_b26_b8
            · exact ok_root_9_11_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12633)
            · exact ok_root_9_11_1_b26_b10
            · exact ok_root_9_11_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12657)
            · exact ok_root_9_11_1_b26_b12
            · exact ok_root_9_11_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12658)
            · exact ok_root_9_11_1_b26_b14
            · exact ok_root_9_11_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12720)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
            · exact ok_root_9_11_1_b26_b16
            · exact ok_root_9_11_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
            · exact ok_root_9_11_1_b26_b18
            · exact ok_root_9_11_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
            · exact ok_root_9_11_1_b26_b20
            · exact ok_root_9_11_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_11_1_b26_b22
            · exact ok_root_9_11_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12721)
            · exact ok_root_9_11_1_b26_b24
            · exact ok_root_9_11_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12755)
            · exact ok_root_9_11_1_b26_b26
            · exact ok_root_9_11_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12789)
            · exact ok_root_9_11_1_b26_b28
            · exact ok_root_9_11_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12820)
            · exact ok_root_9_11_1_b26_b30
            · exact ok_root_9_11_1_b26_b31

theorem ok_root_9_11_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_1.r suffix12821 = some suffix12827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.l T4_11.r T5_1.r ([0, 17, 1571681510504531066, 441348511109417626, 1931336162545108714, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix12827
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
