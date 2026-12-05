import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_09.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_7_0_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r suffix4143 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_10_7_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.l suffix3854 = some suffix4163 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.l suffix3855 = some suffix4163
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_10_7_0_b8_b0
            · exact ok_root_10_7_0_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3876)
            · exact ok_root_10_7_0_b8_b2
            · exact ok_root_10_7_0_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3916)
            · exact ok_root_10_7_0_b8_b4
            · exact ok_root_10_7_0_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
            · exact ok_root_10_7_0_b8_b6
            · exact ok_root_10_7_0_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
            · exact ok_root_10_7_0_b8_b8
            · exact ok_root_10_7_0_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
            · exact ok_root_10_7_0_b8_b10
            · exact ok_root_10_7_0_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_10_7_0_b8_b12
            · exact ok_root_10_7_0_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
            · exact ok_root_10_7_0_b8_b14
            · exact ok_root_10_7_0_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
            · exact ok_root_10_7_0_b8_b16
            · exact ok_root_10_7_0_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
            · exact ok_root_10_7_0_b8_b18
            · exact ok_root_10_7_0_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_10_7_0_b8_b20
            · exact ok_root_10_7_0_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_10_7_0_b8_b22
            · exact ok_root_10_7_0_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_10_7_0_b8_b24
            · exact ok_root_10_7_0_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_10_7_0_b8_b26
            · exact ok_root_10_7_0_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_10_7_0_b8_b28
            · exact ok_root_10_7_0_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
            · exact ok_root_10_7_0_b8_b30
            · exact ok_root_10_7_0_b8_b31

theorem ok_root_10_7_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l suffix4164 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l ([3655225258747752902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_10_7_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r suffix4165 = some suffix4166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r ([3646385700555771910] ++ tail) = some tail from by
      intro tail
      rfl) suffix4166
  | decide +kernel

theorem ok_root_10_7_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l suffix4166 = some suffix4199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l ([0, 35, 1339, 35, 427, 35, 35, 35, 35, 35, 1339, 35, 1339, 35, 35, 35, 35, 35, 1339, 35, 427, 35, 35, 35, 35, 35, 1339, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4199
  | decide +kernel

theorem ok_root_10_7_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r suffix4199 = some suffix4232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r ([0, 359, 359, 359, 359, 359, 359, 359, 359, 1339, 359, 1339, 359, 359, 359, 359, 359, 1339, 1339, 1339, 1339, 359, 359, 359, 359, 1339, 1339, 1339, 1339, 1339, 359, 35, 359] ++ tail) = some tail from by
      intro tail
      rfl) suffix4232
  | decide +kernel

theorem ok_root_10_7_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l suffix4232 = some suffix4265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l ([0, 35, 2840765113230155782, 35, 35, 35, 795, 35, 35, 35, 1391, 35, 35, 35, 1940573834182287366, 35, 35, 35, 2723706861959643142, 35, 35, 35, 2030452355523985414, 35, 35, 35, 2750789877789769734, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4265
  | decide +kernel

theorem ok_root_10_7_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r suffix4265 = some suffix4298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r ([0, 359, 359, 359, 359, 359, 359, 359, 359, 2813813927126171654, 359, 359, 359, 795, 359, 359, 359, 1, 1, 359, 359, 2039415703095500806, 1, 359, 359, 2687722096928571398, 1, 1339, 359, 2003492407711842310, 1994450178645065734, 35, 359] ++ tail) = some tail from by
      intro tail
      rfl) suffix4298
  | decide +kernel

theorem ok_root_10_7_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l suffix4298 = some suffix4331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4331
  | decide +kernel

theorem ok_root_10_7_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r suffix4331 = some suffix4364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r ([0, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4364
  | decide +kernel

theorem ok_root_10_7_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l suffix4364 = some suffix4365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l ([3452598459661444122] ++ tail) = some tail from by
      intro tail
      rfl) suffix4365
  | decide +kernel

theorem ok_root_10_7_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r suffix4365 = some suffix4366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r ([3718627497050403190] ++ tail) = some tail from by
      intro tail
      rfl) suffix4366
  | decide +kernel

theorem ok_root_10_7_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l suffix4366 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l ([0, 35, 1391, 35, 1339, 35, 35, 35, 35, 615, 1391, 615, 1391, 35, 615, 35, 35, 35, 1339, 35, 1339, 35, 35, 35, 35, 1391, 1391, 1391, 1391, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_7_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r suffix4399 = some suffix4432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r ([0, 1339, 1391, 1339, 1339, 1339, 359, 359, 359, 1391, 1391, 1391, 1391, 1391, 1391, 615, 1391, 1339, 1339, 1339, 1339, 1339, 1339, 35, 359, 1391, 1391, 1339, 1339, 1339, 1339, 1339, 1339] ++ tail) = some tail from by
      intro tail
      rfl) suffix4432
  | decide +kernel

theorem ok_root_10_7_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l suffix4432 = some suffix4465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l ([0, 35, 1391, 35, 35, 35, 1391, 35, 35, 615, 1391, 35, 615, 615, 1391, 35, 35, 35, 1391, 35, 35, 35, 1391, 35, 35, 1391, 1391, 35, 35, 1391, 1391, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4465
  | decide +kernel

theorem ok_root_10_7_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r suffix4465 = some suffix4497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r ([0, 1391, 1391, 1391, 359, 1391, 1515, 359, 359, 1391, 1391, 1391, 1391, 1391, 1391, 615, 1391, 1391, 2633749351740203014, 1339, 1339, 1958570700593299462, 1940521306623115270, 35, 359, 1391, 1391, 1391, 1391, 1391, 1391, 1391] ++ tail) = some tail from by
      intro tail
      rfl) suffix4497
  | decide +kernel

theorem ok_root_10_7_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l suffix4497 = some suffix4530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4530
  | decide +kernel

theorem ok_root_10_7_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r suffix4530 = some suffix4563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r ([0, 35, 359, 35, 359, 35, 359, 35, 359, 615, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 35, 35, 1339, 35, 359, 35, 359, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4563
  | decide +kernel

theorem ok_root_10_7_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l suffix4563 = some suffix4564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l ([3511426799079796742] ++ tail) = some tail from by
      intro tail
      rfl) suffix4564
  | decide +kernel

theorem ok_root_10_7_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r suffix4564 = some suffix4565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r ([3254696065016528902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4565
  | decide +kernel

theorem ok_root_10_7_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l suffix4565 = some suffix4595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l ([0, 35, 1339, 35, 1339, 35, 35, 35, 35, 35, 1339, 35, 1339, 35, 35, 35, 35, 1339, 1339, 35, 1339, 35, 35, 1339, 1339, 1339, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4595
  | decide +kernel

theorem ok_root_10_7_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r suffix4595 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r ([3682379192926908422] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_10_7_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l suffix4596 = some suffix4597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l ([2417444825967329286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4597
  | decide +kernel

theorem ok_root_10_7_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r suffix4597 = some suffix4598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r ([2417339848057765894] ++ tail) = some tail from by
      intro tail
      rfl) suffix4598
  | decide +kernel

theorem ok_root_10_7_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l suffix4598 = some suffix4631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4631
  | decide +kernel

theorem ok_root_10_7_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r suffix4631 = some suffix4664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r ([0, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 359, 35, 35, 1339, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4664
  | decide +kernel

theorem ok_root_10_7_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l suffix4664 = some suffix4665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l ([3371771161215885918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4665
  | decide +kernel

theorem ok_root_10_7_0_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r suffix4665 = some suffix4666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r ([3444092921571033094] ++ tail) = some tail from by
      intro tail
      rfl) suffix4666
  | decide +kernel

theorem ok_root_10_7_0_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l suffix4666 = some suffix4694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l ([0, 35, 1339, 35, 1339, 35, 35, 35, 35, 1391, 1391, 1391, 1339, 35, 35, 35, 35, 1339, 1339, 35, 35, 35, 35, 1391, 1339, 1339, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4694
  | decide +kernel

theorem ok_root_10_7_0_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r suffix4694 = some suffix4695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r ([3673503539813020070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4695
  | decide +kernel

theorem ok_root_10_7_0_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l suffix4695 = some suffix4696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l ([2435933565245038598] ++ tail) = some tail from by
      intro tail
      rfl) suffix4696
  | decide +kernel

theorem ok_root_10_7_0_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r suffix4696 = some suffix4697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r ([2399694550615367686] ++ tail) = some tail from by
      intro tail
      rfl) suffix4697
  | decide +kernel

theorem ok_root_10_7_0_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l suffix4697 = some suffix4730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4730
  | decide +kernel

theorem ok_root_10_7_0_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r suffix4730 = some suffix4763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r ([0, 35, 1339, 35, 35, 35, 35, 35, 35, 35, 1339, 35, 1339, 35, 1339, 35, 35, 35, 1339, 35, 1339, 35, 1339, 35, 35, 35, 1339, 35, 1339, 35, 1339, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4763
  | decide +kernel

theorem ok_root_10_7_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.r suffix4163 = some suffix4763 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.l T5_0.r suffix4164 = some suffix4763
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4563)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_10_7_0_b9_b0
            · exact ok_root_10_7_0_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
            · exact ok_root_10_7_0_b9_b2
            · exact ok_root_10_7_0_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_10_7_0_b9_b4
            · exact ok_root_10_7_0_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4331)
            · exact ok_root_10_7_0_b9_b6
            · exact ok_root_10_7_0_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
            · exact ok_root_10_7_0_b9_b8
            · exact ok_root_10_7_0_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
            · exact ok_root_10_7_0_b9_b10
            · exact ok_root_10_7_0_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
            · exact ok_root_10_7_0_b9_b12
            · exact ok_root_10_7_0_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4530)
            · exact ok_root_10_7_0_b9_b14
            · exact ok_root_10_7_0_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4664)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
            · exact ok_root_10_7_0_b9_b16
            · exact ok_root_10_7_0_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4595)
            · exact ok_root_10_7_0_b9_b18
            · exact ok_root_10_7_0_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
            · exact ok_root_10_7_0_b9_b20
            · exact ok_root_10_7_0_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4631)
            · exact ok_root_10_7_0_b9_b22
            · exact ok_root_10_7_0_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_10_7_0_b9_b24
            · exact ok_root_10_7_0_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
            · exact ok_root_10_7_0_b9_b26
            · exact ok_root_10_7_0_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4696)
            · exact ok_root_10_7_0_b9_b28
            · exact ok_root_10_7_0_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4730)
            · exact ok_root_10_7_0_b9_b30
            · exact ok_root_10_7_0_b9_b31

theorem ok_root_10_7_0_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.l suffix4764 = some suffix4765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.l ([3433449364732942514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4765
  | decide +kernel

theorem ok_root_10_7_0_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.r suffix4765 = some suffix4797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.r ([0, 35, 35, 5, 427, 35, 35, 35, 35, 35, 35, 4149345782987192314, 4212378585475356658, 35, 35, 35, 35, 35, 35, 427, 35, 35, 35, 35, 35, 35, 5, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4797
  | decide +kernel

theorem ok_root_10_7_0_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.l suffix4797 = some suffix4797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4797
  | decide +kernel

theorem ok_root_10_7_0_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.r suffix4797 = some suffix4798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.r ([3824510465472207602] ++ tail) = some tail from by
      intro tail
      rfl) suffix4798
  | decide +kernel

theorem ok_root_10_7_0_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.l suffix4798 = some suffix4807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.l ([0, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4807
  | decide +kernel

theorem ok_root_10_7_0_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.r suffix4807 = some suffix4840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4840
  | decide +kernel

theorem ok_root_10_7_0_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.l suffix4840 = some suffix4840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4840
  | decide +kernel

theorem ok_root_10_7_0_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.r suffix4840 = some suffix4853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4853
  | decide +kernel

theorem ok_root_10_7_0_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.l suffix4853 = some suffix4854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.l ([3289598059380468018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4854
  | decide +kernel

theorem ok_root_10_7_0_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.r suffix4854 = some suffix4887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.r ([0, 35, 35, 4068368950633093138, 4131392957019846682, 35, 35, 35, 35, 13, 1391, 13, 4059423323903711298, 35, 35, 3969193001665100090, 35, 35, 35, 3942514451931240250, 3996557647384246042, 35, 35, 35, 35, 13, 1391, 13, 3924561625989052234, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4887
  | decide +kernel

theorem ok_root_10_7_0_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.l suffix4887 = some suffix4888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.l ([3343245430362421994] ++ tail) = some tail from by
      intro tail
      rfl) suffix4888
  | decide +kernel

theorem ok_root_10_7_0_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.r suffix4888 = some suffix4889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.r ([3554817855406381874] ++ tail) = some tail from by
      intro tail
      rfl) suffix4889
  | decide +kernel

theorem ok_root_10_7_0_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.l suffix4889 = some suffix4890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.l ([222303666817875862] ++ tail) = some tail from by
      intro tail
      rfl) suffix4890
  | decide +kernel

theorem ok_root_10_7_0_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.r suffix4890 = some suffix4923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4923
  | decide +kernel

theorem ok_root_10_7_0_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.l suffix4923 = some suffix4924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.l ([2090875847776792574] ++ tail) = some tail from by
      intro tail
      rfl) suffix4924
  | decide +kernel

theorem ok_root_10_7_0_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.r suffix4924 = some suffix4949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.r ([0, 35, 35, 3386915268804747262, 35, 35, 2117420415195566078, 4003942189292609534, 35, 3360069464068677630, 35, 35, 2108553850366693374, 35, 35, 3333012484456300542, 35, 35, 35, 35, 35, 3315200250090938366, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4949
  | decide +kernel

theorem ok_root_10_7_0_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.l suffix4949 = some suffix4950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.l ([3244685208744630170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4950
  | decide +kernel

theorem ok_root_10_7_0_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.r suffix4950 = some suffix4965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 5, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4965
  | decide +kernel

theorem ok_root_10_7_0_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.l suffix4965 = some suffix4965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4965
  | decide +kernel

theorem ok_root_10_7_0_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.r suffix4965 = some suffix4967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.l.r ([0, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4967
  | decide +kernel

theorem ok_root_10_7_0_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.l suffix4967 = some suffix4968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.l ([1902779646255974778] ++ tail) = some tail from by
      intro tail
      rfl) suffix4968
  | decide +kernel

theorem ok_root_10_7_0_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.r suffix4968 = some suffix4989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4989
  | decide +kernel

theorem ok_root_10_7_0_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.l suffix4989 = some suffix4989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4989
  | decide +kernel

theorem ok_root_10_7_0_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.r suffix4989 = some suffix4990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.l.r ([411130433753292798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4990
  | decide +kernel

theorem ok_root_10_7_0_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.l suffix4990 = some suffix4991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.l ([3145755550423066690] ++ tail) = some tail from by
      intro tail
      rfl) suffix4991
  | decide +kernel

theorem ok_root_10_7_0_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.r suffix4991 = some suffix5012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.l.r ([0, 35, 35, 3897680765981513290, 35, 35, 35, 35, 13, 13, 13, 35, 35, 35, 35, 13, 3825790297920599458, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix5012
  | decide +kernel

theorem ok_root_10_7_0_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.l suffix5012 = some suffix5012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5012
  | decide +kernel

theorem ok_root_10_7_0_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.r suffix5012 = some suffix5019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.l.r ([0, 5, 35, 3924526441600161682, 3843364891183626346, 3780525602993551122, 3699531178436622146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5019
  | decide +kernel

theorem ok_root_10_7_0_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.l suffix5019 = some suffix5020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.l ([2092185916963129962] ++ tail) = some tail from by
      intro tail
      rfl) suffix5020
  | decide +kernel

theorem ok_root_10_7_0_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.r suffix5020 = some suffix5045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix5045
  | decide +kernel

theorem ok_root_10_7_0_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.l suffix5045 = some suffix5046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.l ([1461110222623715142] ++ tail) = some tail from by
      intro tail
      rfl) suffix5046
  | decide +kernel

theorem ok_root_10_7_0_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.r suffix5046 = some suffix5065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 3261367606945751038, 35, 35, 35, 35, 35, 35, 3081719991775043278, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix5065
  | decide +kernel

theorem ok_root_10_7_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.r T3_10.l T4_7.r T5_0.l suffix4763 = some suffix5065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_10.l T4_7.r T5_0.l suffix4764 = some suffix5065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4853)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
            · exact ok_root_10_7_0_b10_b0
            · exact ok_root_10_7_0_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
            · exact ok_root_10_7_0_b10_b2
            · exact ok_root_10_7_0_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
            · exact ok_root_10_7_0_b10_b4
            · exact ok_root_10_7_0_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
            · exact ok_root_10_7_0_b10_b6
            · exact ok_root_10_7_0_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
            · exact ok_root_10_7_0_b10_b8
            · exact ok_root_10_7_0_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4888)
            · exact ok_root_10_7_0_b10_b10
            · exact ok_root_10_7_0_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4890)
            · exact ok_root_10_7_0_b10_b12
            · exact ok_root_10_7_0_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4924)
            · exact ok_root_10_7_0_b10_b14
            · exact ok_root_10_7_0_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4950)
            · exact ok_root_10_7_0_b10_b16
            · exact ok_root_10_7_0_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4965)
            · exact ok_root_10_7_0_b10_b18
            · exact ok_root_10_7_0_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
            · exact ok_root_10_7_0_b10_b20
            · exact ok_root_10_7_0_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
            · exact ok_root_10_7_0_b10_b22
            · exact ok_root_10_7_0_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
            · exact ok_root_10_7_0_b10_b24
            · exact ok_root_10_7_0_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
            · exact ok_root_10_7_0_b10_b26
            · exact ok_root_10_7_0_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5020)
            · exact ok_root_10_7_0_b10_b28
            · exact ok_root_10_7_0_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
            · exact ok_root_10_7_0_b10_b30
            · exact ok_root_10_7_0_b10_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
