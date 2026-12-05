import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_07.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_9_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l suffix4931 = some suffix4955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l ([0, 251, 251, 1251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4955
  | decide +kernel

theorem ok_root_4_9_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r suffix4955 = some suffix4988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r ([0, 251, 251, 1251, 1527, 251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1527, 1527, 1527, 251, 251, 1251, 1527, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4988
  | decide +kernel

theorem ok_root_4_9_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l suffix4988 = some suffix5012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1373446115085488142, 251, 251, 251, 251, 981694863752491302, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5012
  | decide +kernel

theorem ok_root_4_9_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r suffix5012 = some suffix5045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r ([0, 251, 1167, 251, 775, 251, 251, 251, 251, 251, 775, 251, 775, 251, 251, 251, 251, 1769621594849099782, 1167, 1823594533260525574, 2192722173001252870, 251, 251, 251, 251, 1337513954830737430, 1796678351165300742, 1409510062083264518, 775, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5045
  | decide +kernel

theorem ok_root_4_9_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l suffix5045 = some suffix5046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l ([1283524377253859686] ++ tail) = some tail from by
      intro tail
      rfl) suffix5046
  | decide +kernel

theorem ok_root_4_9_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r suffix5046 = some suffix5077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r ([0, 1527, 775, 1527, 775, 251, 251, 251, 1055, 1527, 775, 1527, 775, 251, 251, 251, 251, 1527, 1527, 1527, 251, 251, 1527, 1527, 1527, 775, 775, 251, 251, 251, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix5077
  | decide +kernel

theorem ok_root_4_9_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l suffix5077 = some suffix5110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5110
  | decide +kernel

theorem ok_root_4_9_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r suffix5110 = some suffix5143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5143
  | decide +kernel

theorem ok_root_4_9_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l suffix5143 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_4_9_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r suffix5171 = some suffix5204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5204
  | decide +kernel

theorem ok_root_4_9_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_8.r suffix4258 = some suffix5204 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.r T5_8.r suffix4259 = some suffix5204
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
            · exact ok_root_4_9_8_b19_b0
            · exact ok_root_4_9_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
            · exact ok_root_4_9_8_b19_b2
            · exact ok_root_4_9_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4420)
            · exact ok_root_4_9_8_b19_b4
            · exact ok_root_4_9_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4486)
            · exact ok_root_4_9_8_b19_b6
            · exact ok_root_4_9_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4552)
            · exact ok_root_4_9_8_b19_b8
            · exact ok_root_4_9_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
            · exact ok_root_4_9_8_b19_b10
            · exact ok_root_4_9_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
            · exact ok_root_4_9_8_b19_b12
            · exact ok_root_4_9_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4746)
            · exact ok_root_4_9_8_b19_b14
            · exact ok_root_4_9_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4799)
            · exact ok_root_4_9_8_b19_b16
            · exact ok_root_4_9_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4842)
            · exact ok_root_4_9_8_b19_b18
            · exact ok_root_4_9_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_4_9_8_b19_b20
            · exact ok_root_4_9_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
            · exact ok_root_4_9_8_b19_b22
            · exact ok_root_4_9_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
            · exact ok_root_4_9_8_b19_b24
            · exact ok_root_4_9_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
            · exact ok_root_4_9_8_b19_b26
            · exact ok_root_4_9_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
            · exact ok_root_4_9_8_b19_b28
            · exact ok_root_4_9_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_4_9_8_b19_b30
            · exact ok_root_4_9_8_b19_b31

theorem ok_root_4_9_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_8.l suffix5204 = some suffix5214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_8.l ([0, 6934338199154278, 6785486837960566, 987831195752501246, 21, 6917471920770454, 7101188971032566, 394261695219380222, 21, 7084451583528670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5214
  | decide +kernel

theorem ok_root_4_9_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.l suffix5215 = some suffix5216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.l ([6660048758800150] ++ tail) = some tail from by
      intro tail
      rfl) suffix5216
  | decide +kernel

theorem ok_root_4_9_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.r suffix5216 = some suffix5238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.r ([0, 1047, 1047, 1047, 1047, 1047, 251, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix5238
  | decide +kernel

theorem ok_root_4_9_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.l suffix5238 = some suffix5271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5271
  | decide +kernel

theorem ok_root_4_9_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.r suffix5271 = some suffix5304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.r ([0, 251, 1047, 251, 251, 1047, 1047, 251, 1047, 251, 251, 251, 231, 251, 1047, 251, 251, 251, 251, 251, 251, 251, 1047, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5304
  | decide +kernel

theorem ok_root_4_9_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.l suffix5304 = some suffix5305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.l ([1496393888521719806] ++ tail) = some tail from by
      intro tail
      rfl) suffix5305
  | decide +kernel

theorem ok_root_4_9_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.r suffix5305 = some suffix5306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.r ([2459648786900578302] ++ tail) = some tail from by
      intro tail
      rfl) suffix5306
  | decide +kernel

theorem ok_root_4_9_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.l suffix5306 = some suffix5307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.l ([1838513931772399614] ++ tail) = some tail from by
      intro tail
      rfl) suffix5307
  | decide +kernel

theorem ok_root_4_9_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.r suffix5307 = some suffix5308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.r ([2729715694280994814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5308
  | decide +kernel

theorem ok_root_4_9_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.l suffix5308 = some suffix5309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.l ([6538479896588126] ++ tail) = some tail from by
      intro tail
      rfl) suffix5309
  | decide +kernel

theorem ok_root_4_9_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.r suffix5309 = some suffix5327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.r ([0, 1047, 251, 1047, 1047, 1047, 251, 1047, 1047, 2720839457970196478, 251, 1047, 1047, 1047, 251, 1047, 21, 2198361857337798654] ++ tail) = some tail from by
      intro tail
      rfl) suffix5327
  | decide +kernel

theorem ok_root_4_9_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.l suffix5327 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_4_9_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.r suffix5357 = some suffix5390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.r ([0, 251, 231, 231, 231, 251, 251, 251, 231, 231, 231, 231, 231, 251, 231, 231, 231, 251, 251, 251, 231, 251, 251, 251, 251, 251, 251, 251, 231, 251, 251, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix5390
  | decide +kernel

theorem ok_root_4_9_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.l suffix5390 = some suffix5390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5390
  | decide +kernel

theorem ok_root_4_9_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.r suffix5390 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.r ([1847186364888969214] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_4_9_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.l suffix5391 = some suffix5392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.l ([1217105638499291134] ++ tail) = some tail from by
      intro tail
      rfl) suffix5392
  | decide +kernel

theorem ok_root_4_9_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.r suffix5392 = some suffix5393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.r ([2090240401975177214] ++ tail) = some tail from by
      intro tail
      rfl) suffix5393
  | decide +kernel

theorem ok_root_4_9_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.l suffix5393 = some suffix5394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.l ([502798886510350334] ++ tail) = some tail from by
      intro tail
      rfl) suffix5394
  | decide +kernel

theorem ok_root_4_9_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.r suffix5394 = some suffix5395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.r ([947906615719641086] ++ tail) = some tail from by
      intro tail
      rfl) suffix5395
  | decide +kernel

theorem ok_root_4_9_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.l suffix5395 = some suffix5427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 1793658367242170366, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1505841184409227262, 251, 251, 251, 2442004468106399742, 1946824717690236926, 251, 251, 251, 251, 251, 1415558588073201662, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5427
  | decide +kernel

theorem ok_root_4_9_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.r suffix5427 = some suffix5460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.r ([0, 251, 1047, 251, 251, 1047, 1047, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 3464196698773028862, 1167, 251, 251, 3108255024907341822, 3842041850780508158, 251, 3824018922306519038, 251, 251, 251, 251, 251, 1167, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5460
  | decide +kernel

theorem ok_root_4_9_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.l suffix5460 = some suffix5461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.l ([1676827809720610814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5461
  | decide +kernel

theorem ok_root_4_9_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.r suffix5461 = some suffix5462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.r ([2550107472592056318] ++ tail) = some tail from by
      intro tail
      rfl) suffix5462
  | decide +kernel

theorem ok_root_4_9_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.l suffix5462 = some suffix5463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.l ([1982941020448632830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5463
  | decide +kernel

theorem ok_root_4_9_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.r suffix5463 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.r ([2793170357256359934] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_4_9_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.l suffix5464 = some suffix5465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.l ([358038732191305726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5465
  | decide +kernel

theorem ok_root_4_9_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.r suffix5465 = some suffix5466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.r ([641297667236298750] ++ tail) = some tail from by
      intro tail
      rfl) suffix5466
  | decide +kernel

theorem ok_root_4_9_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.l suffix5466 = some suffix5497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5497
  | decide +kernel

theorem ok_root_4_9_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.r suffix5497 = some suffix5530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5530
  | decide +kernel

theorem ok_root_4_9_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.l suffix5530 = some suffix5531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5531
  | decide +kernel

theorem ok_root_4_9_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.r suffix5531 = some suffix5532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.r ([1982663446053007358] ++ tail) = some tail from by
      intro tail
      rfl) suffix5532
  | decide +kernel

theorem ok_root_4_9_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.l suffix5532 = some suffix5533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.l ([1388545550296379390] ++ tail) = some tail from by
      intro tail
      rfl) suffix5533
  | decide +kernel

theorem ok_root_4_9_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.r suffix5533 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.r ([2198722247917801470] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_4_9_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_8.r suffix5214 = some suffix5534 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.r T4_9.l T5_8.r suffix5215 = some suffix5534
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5308)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5304)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5216)
            · exact ok_root_4_9_8_b21_b0
            · exact ok_root_4_9_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5271)
            · exact ok_root_4_9_8_b21_b2
            · exact ok_root_4_9_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5305)
            · exact ok_root_4_9_8_b21_b4
            · exact ok_root_4_9_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
            · exact ok_root_4_9_8_b21_b6
            · exact ok_root_4_9_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5309)
            · exact ok_root_4_9_8_b21_b8
            · exact ok_root_4_9_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_4_9_8_b21_b10
            · exact ok_root_4_9_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_4_9_8_b21_b12
            · exact ok_root_4_9_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
            · exact ok_root_4_9_8_b21_b14
            · exact ok_root_4_9_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5394)
            · exact ok_root_4_9_8_b21_b16
            · exact ok_root_4_9_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
            · exact ok_root_4_9_8_b21_b18
            · exact ok_root_4_9_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5461)
            · exact ok_root_4_9_8_b21_b20
            · exact ok_root_4_9_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
            · exact ok_root_4_9_8_b21_b22
            · exact ok_root_4_9_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5465)
            · exact ok_root_4_9_8_b21_b24
            · exact ok_root_4_9_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5497)
            · exact ok_root_4_9_8_b21_b26
            · exact ok_root_4_9_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5531)
            · exact ok_root_4_9_8_b21_b28
            · exact ok_root_4_9_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5533)
            · exact ok_root_4_9_8_b21_b30
            · exact ok_root_4_9_8_b21_b31

theorem ok_root_4_9_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_8.l suffix5534 = some suffix5544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_8.l ([0, 510969437685886894, 1461132201777810814, 1505604672564531142, 123879773101444686, 952410162794228974, 934518230437236734, 1650458861302623902, 115065958909583358, 916557287417200326] ++ tail) = some tail from by
      intro tail
      rfl) suffix5544
  | decide +kernel

theorem ok_root_4_9_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l suffix5545 = some suffix5578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5578
  | decide +kernel

theorem ok_root_4_9_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r suffix5578 = some suffix5611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 231, 231, 251, 231, 251, 231, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5611
  | decide +kernel

theorem ok_root_4_9_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l suffix5611 = some suffix5640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l ([0, 251, 251, 1251, 1251, 1251, 251, 1251, 251, 251, 251, 251, 251, 251, 1251, 251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5640
  | decide +kernel

theorem ok_root_4_9_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r suffix5640 = some suffix5673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r ([0, 251, 251, 1251, 1251, 251, 1251, 1251, 1251, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1251, 251, 251, 1251, 1251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5673
  | decide +kernel

theorem ok_root_4_9_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l suffix5673 = some suffix5674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l ([2252792621152202590] ++ tail) = some tail from by
      intro tail
      rfl) suffix5674
  | decide +kernel

theorem ok_root_4_9_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r suffix5674 = some suffix5675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r ([2990942493965291334] ++ tail) = some tail from by
      intro tail
      rfl) suffix5675
  | decide +kernel

theorem ok_root_4_9_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l suffix5675 = some suffix5676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l ([2559208975461830086] ++ tail) = some tail from by
      intro tail
      rfl) suffix5676
  | decide +kernel

theorem ok_root_4_9_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r suffix5676 = some suffix5677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r ([3081278627001232822] ++ tail) = some tail from by
      intro tail
      rfl) suffix5677
  | decide +kernel

theorem ok_root_4_9_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l suffix5677 = some suffix5710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5710
  | decide +kernel

theorem ok_root_4_9_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r suffix5710 = some suffix5743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 231, 251, 231, 251, 231, 251, 231, 231, 231, 231, 231, 251, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix5743
  | decide +kernel

theorem ok_root_4_9_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l suffix5743 = some suffix5776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5776
  | decide +kernel

theorem ok_root_4_9_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r suffix5776 = some suffix5809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r ([0, 231, 231, 251, 231, 251, 231, 251, 231, 231, 231, 251, 231, 231, 231, 251, 231, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 231, 251, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix5809
  | decide +kernel

theorem ok_root_4_9_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l suffix5809 = some suffix5810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l ([1631270004338970622] ++ tail) = some tail from by
      intro tail
      rfl) suffix5810
  | decide +kernel

theorem ok_root_4_9_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r suffix5810 = some suffix5811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r ([2414350427591413758] ++ tail) = some tail from by
      intro tail
      rfl) suffix5811
  | decide +kernel

theorem ok_root_4_9_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l suffix5811 = some suffix5812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l ([2081612529156476726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5812
  | decide +kernel

theorem ok_root_4_9_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r suffix5812 = some suffix5813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r ([2720692169469153014] ++ tail) = some tail from by
      intro tail
      rfl) suffix5813
  | decide +kernel

theorem ok_root_4_9_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l suffix5813 = some suffix5845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5845
  | decide +kernel

theorem ok_root_4_9_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r suffix5845 = some suffix5878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5878
  | decide +kernel

theorem ok_root_4_9_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l suffix5878 = some suffix5894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5894
  | decide +kernel

theorem ok_root_4_9_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r suffix5894 = some suffix5924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5924
  | decide +kernel

theorem ok_root_4_9_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l suffix5924 = some suffix5925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l ([2352122192367701974] ++ tail) = some tail from by
      intro tail
      rfl) suffix5925
  | decide +kernel

theorem ok_root_4_9_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r suffix5925 = some suffix5926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r ([3063290015475412942] ++ tail) = some tail from by
      intro tail
      rfl) suffix5926
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
