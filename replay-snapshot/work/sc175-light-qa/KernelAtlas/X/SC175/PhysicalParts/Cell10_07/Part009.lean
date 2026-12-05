import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_07.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_10.l suffix9501 = some suffix9501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9501
  | decide +kernel

theorem ok_root_3_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_10.r suffix9501 = some suffix9501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9501
  | decide +kernel

theorem ok_root_3_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_10.l suffix9501 = some suffix9502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_10.l ([2948841814874612198] ++ tail) = some tail from by
      intro tail
      rfl) suffix9502
  | decide +kernel

theorem ok_root_3_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_10.r suffix9502 = some suffix9503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_10.r ([4604539198920188634] ++ tail) = some tail from by
      intro tail
      rfl) suffix9503
  | decide +kernel

theorem ok_root_3_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_7.v).add T5_10.v) T1_10 T2_7 T3_3 T4_7 T5_10 suffix9149 = some suffix9503 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_3 T4_7 T5_10 suffix9150 = some suffix9503
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9172)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
            · exact ok_root_3_7_10_b0
            · exact ok_root_3_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9153)
            · exact ok_root_3_7_10_b2
            · exact ok_root_3_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_3_7_10_b4
            · exact ok_root_3_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_3_7_10_b6
            · exact ok_root_3_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
            · exact ok_root_3_7_10_b8
            · exact ok_root_3_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_3_7_10_b10
            · exact ok_root_3_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
            · exact ok_root_3_7_10_b12
            · exact ok_root_3_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
            · exact ok_root_3_7_10_b14
            · exact ok_root_3_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9173)
            · exact ok_root_3_7_10_b16
            · exact ok_root_3_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9175)
            · exact ok_root_3_7_10_b18
            · exact ok_root_3_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
            · exact ok_root_3_7_10_b20
            · exact ok_root_3_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
            · exact ok_root_3_7_10_b22
            · exact ok_root_3_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
            · exact ok_root_3_7_10_b24
            · exact ok_root_3_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9212)
            · exact ok_root_3_7_10_b26
            · exact ok_root_3_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9501)
            · exact ok_root_3_7_10_b28
            · exact ok_root_3_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9502)
            · exact ok_root_3_7_10_b30
            · exact ok_root_3_7_10_b31

theorem ok_root_3_7_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_11.l suffix9504 = some suffix9504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9504
  | decide +kernel

theorem ok_root_3_7_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_11.r suffix9504 = some suffix9504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9504
  | decide +kernel

theorem ok_root_3_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_11.l suffix9504 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_11.l ([0, 3309349687515250910, 1, 3372206945940889606, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_11.r suffix9509 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_11.l suffix9509 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_11.r suffix9509 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_11.l suffix9509 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_11.r suffix9509 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_11.l suffix9509 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_11.r suffix9509 = some suffix9509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9509
  | decide +kernel

theorem ok_root_3_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_11.l suffix9509 = some suffix9519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_11.l ([0, 3300148974347854486, 3709550342227394566, 3547776585168003278, 4132580972935700486, 3565799796799700998, 4159584497988976862, 3637492336266126110, 4429035859782619958, 3574582678661497294] ++ tail) = some tail from by
      intro tail
      rfl) suffix9519
  | decide +kernel

theorem ok_root_3_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_11.r suffix9519 = some suffix9520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_11.r ([4429239393409028102] ++ tail) = some tail from by
      intro tail
      rfl) suffix9520
  | decide +kernel

theorem ok_root_3_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_11.l suffix9520 = some suffix9520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9520
  | decide +kernel

theorem ok_root_3_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_11.r suffix9520 = some suffix9520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9520
  | decide +kernel

theorem ok_root_3_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_11.l suffix9520 = some suffix9521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_11.l ([3529806269959905286] ++ tail) = some tail from by
      intro tail
      rfl) suffix9521
  | decide +kernel

theorem ok_root_3_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_11.r suffix9521 = some suffix9521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9521
  | decide +kernel

theorem ok_root_3_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_11.l suffix9521 = some suffix9521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9521
  | decide +kernel

theorem ok_root_3_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_11.r suffix9521 = some suffix9521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9521
  | decide +kernel

theorem ok_root_3_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_11.l suffix9521 = some suffix9530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_11.l ([0, 1, 1, 3317834574962974726, 3582967067708235782, 3362808921385148422, 1, 3254468340331253766, 3609540982912233478] ++ tail) = some tail from by
      intro tail
      rfl) suffix9530
  | decide +kernel

theorem ok_root_3_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_11.r suffix9530 = some suffix9531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_11.r ([3308204514643238918] ++ tail) = some tail from by
      intro tail
      rfl) suffix9531
  | decide +kernel

theorem ok_root_3_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_11.l suffix9531 = some suffix9531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9531
  | decide +kernel

theorem ok_root_3_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_11.r suffix9531 = some suffix9531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9531
  | decide +kernel

theorem ok_root_3_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_11.l suffix9531 = some suffix9531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9531
  | decide +kernel

theorem ok_root_3_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_11.r suffix9531 = some suffix9531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9531
  | decide +kernel

theorem ok_root_3_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_11.l suffix9531 = some suffix9534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_11.l ([0, 4293647018169032710, 4311068487304224774] ++ tail) = some tail from by
      intro tail
      rfl) suffix9534
  | decide +kernel

theorem ok_root_3_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_11.r suffix9534 = some suffix9534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9534
  | decide +kernel

theorem ok_root_3_7_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.l suffix9535 = some suffix9536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.l ([3700077641066872838] ++ tail) = some tail from by
      intro tail
      rfl) suffix9536
  | decide +kernel

theorem ok_root_3_7_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.r suffix9536 = some suffix9537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.r ([4140498851744546822] ++ tail) = some tail from by
      intro tail
      rfl) suffix9537
  | decide +kernel

theorem ok_root_3_7_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.l suffix9537 = some suffix9570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.l ([0, 79, 179, 79, 79, 79, 21, 79, 79, 79, 179, 79, 79, 79, 79, 79, 79, 179, 179, 79, 79, 3601270814381285382, 21, 79, 79, 179, 179, 39, 79, 79, 4006032045832265734, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix9570
  | decide +kernel

theorem ok_root_3_7_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.r suffix9570 = some suffix9590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.r ([0, 179, 79, 179, 79, 179, 79, 179, 79, 179, 179, 179, 79, 179, 179, 79, 179, 21, 79, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9590
  | decide +kernel

theorem ok_root_3_7_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.l suffix9590 = some suffix9591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.l ([3529151836813164550] ++ tail) = some tail from by
      intro tail
      rfl) suffix9591
  | decide +kernel

theorem ok_root_3_7_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.r suffix9591 = some suffix9591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9591
  | decide +kernel

theorem ok_root_3_7_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.l suffix9591 = some suffix9592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.l ([3538422583893106694] ++ tail) = some tail from by
      intro tail
      rfl) suffix9592
  | decide +kernel

theorem ok_root_3_7_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.r suffix9592 = some suffix9593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9593
  | decide +kernel

theorem ok_root_3_7_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.l suffix9593 = some suffix9594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.l ([4375080693577752582] ++ tail) = some tail from by
      intro tail
      rfl) suffix9594
  | decide +kernel

theorem ok_root_3_7_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.r suffix9594 = some suffix9595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.r ([4607822355259515494] ++ tail) = some tail from by
      intro tail
      rfl) suffix9595
  | decide +kernel

theorem ok_root_3_7_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.l suffix9595 = some suffix9628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.l ([0, 3844446812867871166, 4528264147080241406, 39, 79, 79, 21, 79, 79, 39, 4320729532040627134, 39, 39, 3871406838022816238, 21, 79, 79, 39, 179, 39, 39, 3961435141727289350, 4357048762601119750, 39, 79, 39, 39, 39, 39, 4276510902253076542, 4608854500786897174, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix9628
  | decide +kernel

theorem ok_root_3_7_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.r suffix9628 = some suffix9651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.r ([0, 21, 79, 21, 79, 21, 4473205934814573938, 21, 79, 179, 21, 79, 179, 21, 79, 21, 4607523262435550434, 21, 39, 4318959244227352314, 21, 79, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9651
  | decide +kernel

theorem ok_root_3_7_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.l suffix9651 = some suffix9652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.l ([3871196435595083782] ++ tail) = some tail from by
      intro tail
      rfl) suffix9652
  | decide +kernel

theorem ok_root_3_7_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.r suffix9652 = some suffix9652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9652
  | decide +kernel

theorem ok_root_3_7_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.l suffix9652 = some suffix9653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.l ([3916583734599925766] ++ tail) = some tail from by
      intro tail
      rfl) suffix9653
  | decide +kernel

theorem ok_root_3_7_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.r suffix9653 = some suffix9654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.r ([4608889989682569238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9654
  | decide +kernel

theorem ok_root_3_7_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.l suffix9654 = some suffix9655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.l ([3699603458843533318] ++ tail) = some tail from by
      intro tail
      rfl) suffix9655
  | decide +kernel

theorem ok_root_3_7_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.r suffix9655 = some suffix9656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.r ([4229890125538754566] ++ tail) = some tail from by
      intro tail
      rfl) suffix9656
  | decide +kernel

theorem ok_root_3_7_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.l suffix9656 = some suffix9689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.l ([0, 179, 179, 79, 179, 1, 1, 79, 79, 39, 179, 39, 39, 3700086389529804806, 3987736725902163974, 79, 79, 3510742570579136518, 179, 179, 179, 1, 1, 3362466538496380934, 3618644466844733446, 3717679377970081798, 179, 39, 39, 3654822231171813382, 3969432665612996614, 3474968422447927302, 3843542964831039494] ++ tail) = some tail from by
      intro tail
      rfl) suffix9689
  | decide +kernel

theorem ok_root_3_7_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.r suffix9689 = some suffix9712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.r ([0, 179, 179, 179, 3942578064792309766, 179, 179, 179, 179, 21, 79, 21, 179, 179, 179, 1, 179, 179, 179, 179, 1, 4275031648438087686, 4607436720771895438] ++ tail) = some tail from by
      intro tail
      rfl) suffix9712
  | decide +kernel

theorem ok_root_3_7_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.l suffix9712 = some suffix9713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9713
  | decide +kernel

theorem ok_root_3_7_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.r suffix9713 = some suffix9713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9713
  | decide +kernel

theorem ok_root_3_7_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.l suffix9713 = some suffix9714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.l ([3511041045757411334] ++ tail) = some tail from by
      intro tail
      rfl) suffix9714
  | decide +kernel

theorem ok_root_3_7_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.r suffix9714 = some suffix9715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.r ([3915538978021777414] ++ tail) = some tail from by
      intro tail
      rfl) suffix9715
  | decide +kernel

theorem ok_root_3_7_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.l suffix9715 = some suffix9716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.l ([4392322156045156358] ++ tail) = some tail from by
      intro tail
      rfl) suffix9716
  | decide +kernel

theorem ok_root_3_7_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.r suffix9716 = some suffix9717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.r ([4454067653352358694] ++ tail) = some tail from by
      intro tail
      rfl) suffix9717
  | decide +kernel

theorem ok_root_3_7_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.l suffix9717 = some suffix9750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.l ([0, 39, 39, 39, 39, 3925107852589080582, 4347655191825833990, 39, 39, 39, 39, 39, 39, 39, 4608389033119285534, 39, 39, 39, 39, 39, 39, 3879782207420604422, 4338252906431938566, 39, 39, 39, 39, 39, 39, 39, 4607910469966422318, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix9750
  | decide +kernel

theorem ok_root_3_7_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.r suffix9750 = some suffix9783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.r ([0, 179, 179, 39, 179, 4608015902932648158, 21, 79, 21, 4436052945931806034, 3994700508497962706, 39, 179, 4607593871115682550, 21, 39, 4373002671131116850, 179, 3985693733682349410, 39, 179, 4607585658174431486, 21, 4607594591396167950, 4363996042101310310, 4039736689111655938, 3769520857355659042, 39, 179, 4553146767610397502, 4093779850230244690, 39, 4021722367693669866] ++ tail) = some tail from by
      intro tail
      rfl) suffix9783
  | decide +kernel

theorem ok_root_3_7_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.l suffix9783 = some suffix9784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.l ([3888710164964646918] ++ tail) = some tail from by
      intro tail
      rfl) suffix9784
  | decide +kernel

theorem ok_root_3_7_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.r suffix9784 = some suffix9784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9784
  | decide +kernel

theorem ok_root_3_7_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.l suffix9784 = some suffix9815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.l ([0, 3781133401917775878, 4077790911816998918, 79, 79, 3691131803834048518, 79, 79, 4015170860312231942, 4446734143424225286, 79, 79, 3844174863357632518, 21, 79, 79, 3753883582031962118, 4068502778248355846, 3628020149437689862, 79, 3663934666109321222, 3592052865015787526, 3861750345456685062, 3978852345783836678, 4446356572274900998, 39, 4410477205649129478, 3816925000585035782, 4149558560993091590, 3745078336660881414, 4113679185819312134] ++ tail) = some tail from by
      intro tail
      rfl) suffix9815
  | decide +kernel

theorem ok_root_3_7_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.r suffix9815 = some suffix9816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.r ([4608042402629386406] ++ tail) = some tail from by
      intro tail
      rfl) suffix9816
  | decide +kernel

theorem ok_root_3_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_11.l suffix9534 = some suffix9816 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_7.r T5_11.l suffix9535 = some suffix9816
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9536)
            · exact ok_root_3_7_11_b26_b0
            · exact ok_root_3_7_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
            · exact ok_root_3_7_11_b26_b2
            · exact ok_root_3_7_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
            · exact ok_root_3_7_11_b26_b4
            · exact ok_root_3_7_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
            · exact ok_root_3_7_11_b26_b6
            · exact ok_root_3_7_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9594)
            · exact ok_root_3_7_11_b26_b8
            · exact ok_root_3_7_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9628)
            · exact ok_root_3_7_11_b26_b10
            · exact ok_root_3_7_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_3_7_11_b26_b12
            · exact ok_root_3_7_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
            · exact ok_root_3_7_11_b26_b14
            · exact ok_root_3_7_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9715)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9655)
            · exact ok_root_3_7_11_b26_b16
            · exact ok_root_3_7_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9689)
            · exact ok_root_3_7_11_b26_b18
            · exact ok_root_3_7_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
            · exact ok_root_3_7_11_b26_b20
            · exact ok_root_3_7_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9714)
            · exact ok_root_3_7_11_b26_b22
            · exact ok_root_3_7_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9716)
            · exact ok_root_3_7_11_b26_b24
            · exact ok_root_3_7_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9750)
            · exact ok_root_3_7_11_b26_b26
            · exact ok_root_3_7_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9784)
            · exact ok_root_3_7_11_b26_b28
            · exact ok_root_3_7_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9815)
            · exact ok_root_3_7_11_b26_b30
            · exact ok_root_3_7_11_b26_b31

theorem ok_root_3_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_11.r suffix9816 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_11.r ([0, 21, 4391017104318580178, 4526126032178782694, 3823564104381761266, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_11.l suffix9822 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_11.r suffix9822 = some suffix9822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9822
  | decide +kernel

theorem ok_root_3_7_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_11.l suffix9822 = some suffix9826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_11.l ([0, 3682528598208159750, 3691140617023119366, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9826
  | decide +kernel

theorem ok_root_3_7_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_11.r suffix9826 = some suffix9826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9826
  | decide +kernel

theorem ok_root_3_7_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_7.v).add T5_11.v) T1_10 T2_7 T3_3 T4_7 T5_11 suffix9503 = some suffix9826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_3 T4_7 T5_11 suffix9504 = some suffix9826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9504)
            · exact ok_root_3_7_11_b0
            · exact ok_root_3_7_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b2
            · exact ok_root_3_7_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b4
            · exact ok_root_3_7_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b6
            · exact ok_root_3_7_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b8
            · exact ok_root_3_7_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
            · exact ok_root_3_7_11_b10
            · exact ok_root_3_7_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
            · exact ok_root_3_7_11_b12
            · exact ok_root_3_7_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
            · exact ok_root_3_7_11_b14
            · exact ok_root_3_7_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
            · exact ok_root_3_7_11_b16
            · exact ok_root_3_7_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9530)
            · exact ok_root_3_7_11_b18
            · exact ok_root_3_7_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_3_7_11_b20
            · exact ok_root_3_7_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_3_7_11_b22
            · exact ok_root_3_7_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
            · exact ok_root_3_7_11_b24
            · exact ok_root_3_7_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_3_7_11_b26
            · exact ok_root_3_7_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
            · exact ok_root_3_7_11_b28
            · exact ok_root_3_7_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9826)
            · exact ok_root_3_7_11_b30
            · exact ok_root_3_7_11_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
