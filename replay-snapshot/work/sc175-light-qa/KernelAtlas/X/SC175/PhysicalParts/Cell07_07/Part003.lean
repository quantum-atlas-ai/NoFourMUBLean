import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_07.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_10.l T5_9.r suffix3740 = some suffix3865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_10.l T5_9.r ([0, 0, 775, 775, 21, 775, 775, 775, 775, 775, 775, 775, 775, 775, 1167, 775, 775, 775, 775, 775, 775, 4607354608995679750, 4607382177811402198, 3931648925884870622, 4021720489237778198, 3904768400473779974, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 3841576899757518518, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 3949663677143313902, 3422742855563726790, 3508310887950028526, 3526325904448008046, 3580368730877939374, 4400699336718520318, 21, 4589771884109131646, 3896059581396660222, 4166081529705705470, 3896121514615312238, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 1167, 1167, 775, 775, 775, 775, 775, 775, 775, 775, 3950014601892057086, 3896121927359033342, 21, 3441143947175374846, 3679596855033090046, 3571678250773999614, 3778605969838444542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3865
  | decide +kernel

theorem ok_root_4_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.r T4_10.r T5_9.l suffix3865 = some suffix3869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.r T4_10.r T5_9.l ([0, 3877863097537224326, 3063133399491694334, 3387005200972394246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3869
  | decide +kernel

theorem ok_root_4_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_10.r T5_9.r suffix3869 = some suffix3872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_10.r T5_9.r ([0, 4111794306926931382, 3616398154500493046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3872
  | decide +kernel

theorem ok_root_4_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_10.l T5_9.l suffix3872 = some suffix3872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3872
  | decide +kernel

theorem ok_root_4_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_10.l T5_9.r suffix3872 = some suffix3872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3872
  | decide +kernel

theorem ok_root_4_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_10.r T5_9.l suffix3872 = some suffix3872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3872
  | decide +kernel

theorem ok_root_4_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_10.r T5_9.r suffix3872 = some suffix3872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3872
  | decide +kernel

theorem ok_root_4_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_10.l T5_9.l suffix3872 = some suffix3873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_10.l T5_9.l ([3996646950754234262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3873
  | decide +kernel

theorem ok_root_4_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_10.l T5_9.r suffix3873 = some suffix3873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3873
  | decide +kernel

theorem ok_root_4_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_10.r T5_9.l suffix3873 = some suffix3873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3873
  | decide +kernel

theorem ok_root_4_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_10.r T5_9.r suffix3873 = some suffix3873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3873
  | decide +kernel

theorem ok_root_4_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_10.l T5_9.l suffix3873 = some suffix3874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_10.l T5_9.l ([3546823929504996766] ++ tail) = some tail from by
      intro tail
      rfl) suffix3874
  | decide +kernel

theorem ok_root_4_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_10.l T5_9.r suffix3874 = some suffix3875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_10.l T5_9.r ([4528088248601583614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3875
  | decide +kernel

theorem ok_root_4_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_10.r T5_9.l suffix3875 = some suffix3875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3875
  | decide +kernel

theorem ok_root_4_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_10.r T5_9.r suffix3875 = some suffix3875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3875
  | decide +kernel

theorem ok_root_4_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_10.l T5_9.l suffix3875 = some suffix3883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_10.l T5_9.l ([0, 3725868049448620030, 3536352402428997630, 5, 3135923788929101822, 2739510942899630078, 3126516616139460606, 3288602479630528510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3883
  | decide +kernel

theorem ok_root_4_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_10.l T5_9.r suffix3883 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_10.l T5_9.r ([0, 4148976938673025022, 3851410321233547262, 3536448876738826238, 3824458800834777086, 3441521861406371838, 3662004325441515518, 3545060955528228862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_4_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_10.r T5_9.l suffix3891 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_4_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_10.r T5_9.r suffix3891 = some suffix3892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_10.r T5_9.r ([4302092165956231166] ++ tail) = some tail from by
      intro tail
      rfl) suffix3892
  | decide +kernel

theorem ok_root_4_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_10.v).add T5_9.v) T1_7 T2_7 T3_4 T4_10 T5_9 suffix3120 = some suffix3892 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_7 T3_4 T4_10 T5_9 suffix3121 = some suffix3892
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_4_10_9_b0
            · exact ok_root_4_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
            · exact ok_root_4_10_9_b2
            · exact ok_root_4_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
            · exact ok_root_4_10_9_b4
            · exact ok_root_4_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
            · exact ok_root_4_10_9_b6
            · exact ok_root_4_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3446)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
            · exact ok_root_4_10_9_b8
            · exact ok_root_4_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3445)
            · exact ok_root_4_10_9_b10
            · exact ok_root_4_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
            · exact ok_root_4_10_9_b12
            · exact ok_root_4_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_4_10_9_b14
            · exact ok_root_4_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
            · exact ok_root_4_10_9_b16
            · exact ok_root_4_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
            · exact ok_root_4_10_9_b18
            · exact ok_root_4_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
            · exact ok_root_4_10_9_b20
            · exact ok_root_4_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
            · exact ok_root_4_10_9_b22
            · exact ok_root_4_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
            · exact ok_root_4_10_9_b24
            · exact ok_root_4_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
            · exact ok_root_4_10_9_b26
            · exact ok_root_4_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
            · exact ok_root_4_10_9_b28
            · exact ok_root_4_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_4_10_9_b30
            · exact ok_root_4_10_9_b31

theorem ok_root_4_10_10 : run_root_4_10 T5_10 suffix3892 = some suffix3896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_10 ([0, 0, 0, 4229694407300583422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3896
  | decide +kernel

theorem ok_root_4_10_11 : run_root_4_10 T5_11 suffix3896 = some suffix3896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3896
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix3046 = some suffix3896 := by
  have h12 : allH [] run_root_4_10 suffix3896 = some suffix3896 := rfl
  have h11 := prepend (f := run_root_4_10) ok_root_4_10_11 h12
  have h10 := prepend (f := run_root_4_10) ok_root_4_10_10 h11
  have h9 := prepend (f := run_root_4_10) ok_root_4_10_9 h10
  have h8 := prepend (f := run_root_4_10) ok_root_4_10_8 h9
  have h7 := prepend (f := run_root_4_10) ok_root_4_10_7 h8
  have h6 := prepend (f := run_root_4_10) ok_root_4_10_6 h7
  have h5 := prepend (f := run_root_4_10) ok_root_4_10_5 h6
  have h4 := prepend (f := run_root_4_10) ok_root_4_10_4 h5
  have h3 := prepend (f := run_root_4_10) ok_root_4_10_3 h4
  have h2 := prepend (f := run_root_4_10) ok_root_4_10_2 h3
  have h1 := prepend (f := run_root_4_10) ok_root_4_10_1 h2
  have h0 := prepend (f := run_root_4_10) ok_root_4_10_0 h1
  exact h0

theorem ok_root_4_11 : run_root_4 T4_11 suffix3896 = some suffix3897 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3897
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix409 = some suffix3897 := by
  have h12 : allH [] run_root_4 suffix3897 = some suffix3897 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix3897 = some suffix3946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2453064441000893558, 2506983275827461710, 4231786441617055750, 1750530060177120574, 1, 1336020984299163110, 4156828987335623430, 4032342795387379718, 4528636598063415702, 3510998677720205106, 7689832433953830, 0, 0, 4608337414848012398, 4195193848510662242, 0, 2037458346300461054, 2947010321465839214, 1271759128089022462, 2370268644435824638, 2569024569768914942, 0, 3216683661120770046, 3797446651034275814, 4328316381904326654, 2675865678960832510, 3535331473121005414, 3324138455375286270, 3760512132465069846, 3843154972998971390, 2784809036327530494, 3379038608665538558, 3905426991861157886, 0, 0, 3081881627523599878, 0, 3536674000805735726, 4130475640617340614, 3671030559328128758, 3958671159613927158, 3554376984121068742, 3940886034595614206, 3734788438303854502, 4076538110225829886, 0, 3778526771501239702, 3429979131906570294, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3946
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3946 = some suffix3953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3270752015501977914, 4608644873165263662, 3934345761477206998, 4068652919285958842, 3709051087301707634, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3953
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3953 = some suffix3972 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 13, 13, 2909333696834423506, 2927347992352868978, 0, 0, 9, 9, 0, 0, 2462464918724932182, 1966981119042786546, 2480097481756864742, 0, 1390520628732110578, 13, 7709121679899178] ++ tail) = some tail from by
      intro tail
      rfl) suffix3972
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3972 = some suffix4034 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 2722614185970032646, 2434682649406681094, 2452486271545356294, 0, 2163764113697219102, 1308687114957734190, 168950954704275362, 2631873846086918150, 1371174559095968630, 7155448759875794, 6662695873125486, 2152728470971673378, 2821323483762647046, 0, 3127295476959641606, 3450956782327447558, 0, 3978457983238541886, 3877605854582400082, 3173272122336220882, 0, 0, 0, 3985691133276153978, 3589848298336332530, 3823561756522908846, 0, 4608633816919361082, 3415874771611560202, 4609152776562768998, 0, 0, 3308184203817700430, 9, 0, 0, 1939950433127806450, 1336529810330056594, 260442560524167522, 0, 0, 2219270538847015654, 1543678007161632154, 2660319855029645318, 2029948530763272526, 1841064867041735550, 917809664777139826, 2453312455816278022, 1390749584849686918, 1750548714745878314, 2146549144728483010, 1246268761912350674, 1633437802831582442, 0, 737621956914902938, 998501663498106114, 21, 8039478940988898, 1434866423761581890, 530100304087512986, 7497705611217242] ++ tail) = some tail from by
      intro tail
      rfl) suffix4034
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4034 = some suffix4175 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 1894567352771448838, 0, 7779712436072822, 7480738769171334, 0, 6969730192665386, 986295949584043310, 1, 0, 519827106291393534, 3217350040173379590, 3625403999800641178, 4609153400257454150, 3951796887439052806, 4607267943994516690, 4607593262459027830, 4240897097840586758, 4096542839101191474, 3817251083839870250, 0, 0, 4609620297572733986, 0, 0, 4518162409768229130, 3536627537496238954, 3564739850852793242, 3600339764319885722, 3680840998054796406, 2388268465296252146, 0, 4609760017187591778, 4610687686813578238, 0, 13, 3190659606504065130, 13, 13, 4608334844387498546, 4474897983264040610, 3118241372450917034, 13, 4455591041109596666, 4610199580784023138, 3136352528167856858, 3272498455223552026, 3434909516609357698, 4123978771411769042, 4611048652993991746, 0, 4113722536032737650, 4610358125290296874, 3199552456733346538, 3344696786925701082, 3493491496652580730, 3592891745527138042, 3709147159925364842, 0, 4059126289758427674, 4382878215140547942, 4609926969986431386, 3852268664535390666, 4240439948571842546, 3924026221289020446, 4610041620035852642, 3617993814762855146, 3934063635847977330, 4394928508896287082, 3529311072328620106, 3754781092863809330, 0, 5, 4051368023590705114, 3672176820691671866, 4231739758176377058, 5, 3555364919958313594, 3988572097281529970, 5, 3771986894657689890, 5, 3854233444175321218, 3691989242294049194, 0, 3485271546452625610, 0, 2560129269860715450, 3081922544610893822, 2668647528492179150, 0, 0, 13, 13, 0, 2209015624898882330, 13, 13, 2867552720458344626, 0, 2973967854482410774, 13, 2955997436697636278, 3200449656968063578, 13, 13, 3536655475330260502, 4150578310167927810, 2568705778207920126, 3002458398510288174, 3336221750065613522, 2606203204003671118, 0, 2992122991066422862, 3254624794126305874, 1902709277443853606, 13, 3127424554364837518, 3407931899686664746, 1767698045863832942, 2209833660992006826, 3325312066046139582, 3781239611456494322, 2469741227873689598, 3011623927732452798, 5, 3583081494274382378, 2442869421593829374, 3101937813231410750, 3417638387464378986, 2309304278438243462, 2669724189746613002, 3327108998432250522, 0, 7805390254365546, 2949029359865360390, 0, 863704857943307570, 0, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4175
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4175 = some suffix4215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([7623763985551966, 21, 7171241929673594, 0, 3063627393643060734, 0, 3688454754929206834, 4608459427817627862, 4608200088858715022, 4610103841902711518, 4276899368113542602, 0, 0, 3845471557048637482, 3827448362207753858, 3362923936152033554, 3655952228876818474, 3538832087119304986, 0, 3674625041385674778, 2850017708598905210, 17, 3467142799370729842, 0, 0, 2669601045366679914, 2903788225814063154, 3066173680745716482, 3611697792122165738, 1994571274337234094, 2570900084960504498, 3494314557889845506, 2670243159846447658, 3557232384263043698, 13, 0, 0, 7073995213974106, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4215
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4215 = some suffix4230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7661834671393338, 881262976279645090, 0, 3555231849569590478, 0, 0, 0, 0, 0, 0, 1264697863995443738, 1796157804103584122, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4230
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_7.v) T1_7 T2_7 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_07
