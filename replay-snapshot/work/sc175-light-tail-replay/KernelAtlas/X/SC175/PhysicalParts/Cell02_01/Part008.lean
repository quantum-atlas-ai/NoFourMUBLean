import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_10_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_2.r.r suffix8644 = some suffix8645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.l T4_10.l.r T5_2.r.r ([7311324903856394] ++ tail) = some tail from by
      intro tail
      rfl) suffix8645
  | decide +kernel

theorem ok_root_8_10_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.l suffix8645 = some suffix8645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8645
  | decide +kernel

theorem ok_root_8_10_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.r suffix8645 = some suffix8646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.l T5_2.r.r ([557836130540582666] ++ tail) = some tail from by
      intro tail
      rfl) suffix8646
  | decide +kernel

theorem ok_root_8_10_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.l suffix8646 = some suffix8646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8646
  | decide +kernel

theorem ok_root_8_10_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.r suffix8646 = some suffix8647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_10.l.r T5_2.r.r ([7565982020917730] ++ tail) = some tail from by
      intro tail
      rfl) suffix8647
  | decide +kernel

theorem ok_root_8_10_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_10.l T5_2.r suffix8367 = some suffix8647 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_8.r T4_10.l T5_2.r suffix8368 = some suffix8647
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
            · exact ok_root_8_10_2_b29_b0
            · exact ok_root_8_10_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
            · exact ok_root_8_10_2_b29_b2
            · exact ok_root_8_10_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8437)
            · exact ok_root_8_10_2_b29_b4
            · exact ok_root_8_10_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8471)
            · exact ok_root_8_10_2_b29_b6
            · exact ok_root_8_10_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
            · exact ok_root_8_10_2_b29_b8
            · exact ok_root_8_10_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
            · exact ok_root_8_10_2_b29_b10
            · exact ok_root_8_10_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
            · exact ok_root_8_10_2_b29_b12
            · exact ok_root_8_10_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8510)
            · exact ok_root_8_10_2_b29_b14
            · exact ok_root_8_10_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
            · exact ok_root_8_10_2_b29_b16
            · exact ok_root_8_10_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
            · exact ok_root_8_10_2_b29_b18
            · exact ok_root_8_10_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8576)
            · exact ok_root_8_10_2_b29_b20
            · exact ok_root_8_10_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
            · exact ok_root_8_10_2_b29_b22
            · exact ok_root_8_10_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
            · exact ok_root_8_10_2_b29_b24
            · exact ok_root_8_10_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
            · exact ok_root_8_10_2_b29_b26
            · exact ok_root_8_10_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
            · exact ok_root_8_10_2_b29_b28
            · exact ok_root_8_10_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
            · exact ok_root_8_10_2_b29_b30
            · exact ok_root_8_10_2_b29_b31

theorem ok_root_8_10_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_2.l suffix8647 = some suffix8647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8647
  | decide +kernel

theorem ok_root_8_10_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_2.r suffix8647 = some suffix8664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_10.r T5_2.r ([0, 6071059135815038, 5152185603129054, 4844528631353278, 6246628825734670, 5336508461461470, 149135372338253822, 5859824507280622, 6017733342010782, 21, 6414793421544434, 21, 7003530249640990, 6480901209738662, 6098005550534054, 21, 6836250308025218] ++ tail) = some tail from by
      intro tail
      rfl) suffix8664
  | decide +kernel

theorem ok_root_8_10_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_10.v).add T5_2.v) T1_2 T2_1 T3_8 T4_10 T5_2 suffix6725 = some suffix8664 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_8 T4_10 T5_2 suffix6726 = some suffix8664
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7590)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
            · exact ok_root_8_10_2_b0
            · exact ok_root_8_10_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6937)
            · exact ok_root_8_10_2_b2
            · exact ok_root_8_10_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_8_10_2_b4
            · exact ok_root_8_10_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_8_10_2_b6
            · exact ok_root_8_10_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
            · exact ok_root_8_10_2_b8
            · exact ok_root_8_10_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7424)
            · exact ok_root_8_10_2_b10
            · exact ok_root_8_10_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7426)
            · exact ok_root_8_10_2_b12
            · exact ok_root_8_10_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
            · exact ok_root_8_10_2_b14
            · exact ok_root_8_10_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
            · exact ok_root_8_10_2_b16
            · exact ok_root_8_10_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7757)
            · exact ok_root_8_10_2_b18
            · exact ok_root_8_10_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
            · exact ok_root_8_10_2_b20
            · exact ok_root_8_10_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_8_10_2_b22
            · exact ok_root_8_10_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_8_10_2_b24
            · exact ok_root_8_10_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
            · exact ok_root_8_10_2_b26
            · exact ok_root_8_10_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
            · exact ok_root_8_10_2_b28
            · exact ok_root_8_10_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
            · exact ok_root_8_10_2_b30
            · exact ok_root_8_10_2_b31

theorem ok_root_8_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_3.l suffix8665 = some suffix8762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_3.l ([0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 271, 17, 17, 17, 3995528118235306106, 17, 271, 17, 271, 271, 271, 17, 4012715572801640642, 17, 0, 17, 271, 17, 271, 17, 271, 271, 271, 17, 17, 0, 271, 17, 17, 271, 271, 271, 17, 271, 271, 271, 17, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 3616398882698556522, 0, 17, 17, 17, 17, 271, 17, 17, 271, 17, 271, 271, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8762
  | decide +kernel

theorem ok_root_8_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_3.r suffix8762 = some suffix8763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_3.r ([3386714250068969186] ++ tail) = some tail from by
      intro tail
      rfl) suffix8763
  | decide +kernel

theorem ok_root_8_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_3.l suffix8763 = some suffix8764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_3.l ([2287835811621956394] ++ tail) = some tail from by
      intro tail
      rfl) suffix8764
  | decide +kernel

theorem ok_root_8_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_3.r suffix8764 = some suffix8764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8764
  | decide +kernel

theorem ok_root_8_10_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l suffix8765 = some suffix8766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l ([3287635032403729274] ++ tail) = some tail from by
      intro tail
      rfl) suffix8766
  | decide +kernel

theorem ok_root_8_10_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r suffix8766 = some suffix8767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r ([3742498994249841298] ++ tail) = some tail from by
      intro tail
      rfl) suffix8767
  | decide +kernel

theorem ok_root_8_10_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l suffix8767 = some suffix8768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8768
  | decide +kernel

theorem ok_root_8_10_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r suffix8768 = some suffix8768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8768
  | decide +kernel

theorem ok_root_8_10_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l suffix8768 = some suffix8769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l ([3616397839552527502] ++ tail) = some tail from by
      intro tail
      rfl) suffix8769
  | decide +kernel

theorem ok_root_8_10_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r suffix8769 = some suffix8770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r ([3797017139953539770] ++ tail) = some tail from by
      intro tail
      rfl) suffix8770
  | decide +kernel

theorem ok_root_8_10_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l suffix8770 = some suffix8771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l ([2981390120446180502] ++ tail) = some tail from by
      intro tail
      rfl) suffix8771
  | decide +kernel

theorem ok_root_8_10_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r suffix8771 = some suffix8771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8771
  | decide +kernel

theorem ok_root_8_10_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l suffix8771 = some suffix8803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l ([0, 17, 17, 17, 2738195466046975054, 17, 17, 17, 17, 17, 17, 17, 11, 2774224271681031190, 17, 17, 2855289219449838606, 17, 17, 17, 11, 3350685659362081674, 643, 643, 1003, 1003, 17, 17, 11, 11, 643, 2702166711960906846] ++ tail) = some tail from by
      intro tail
      rfl) suffix8803
  | decide +kernel

theorem ok_root_8_10_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r suffix8803 = some suffix8804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r ([3440757274028431906] ++ tail) = some tail from by
      intro tail
      rfl) suffix8804
  | decide +kernel

theorem ok_root_8_10_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l suffix8804 = some suffix8805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l ([2540036961982811158] ++ tail) = some tail from by
      intro tail
      rfl) suffix8805
  | decide +kernel

theorem ok_root_8_10_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r suffix8805 = some suffix8806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8806
  | decide +kernel

theorem ok_root_8_10_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l suffix8806 = some suffix8832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l ([0, 11, 11, 643, 11, 11, 11, 2639116231345523830, 11, 11, 11, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix8832
  | decide +kernel

theorem ok_root_8_10_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r suffix8832 = some suffix8833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r ([3886613628622953234] ++ tail) = some tail from by
      intro tail
      rfl) suffix8833
  | decide +kernel

theorem ok_root_8_10_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l suffix8833 = some suffix8834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l ([2675144822063680710] ++ tail) = some tail from by
      intro tail
      rfl) suffix8834
  | decide +kernel

theorem ok_root_8_10_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r suffix8834 = some suffix8835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r ([3134512430681193434] ++ tail) = some tail from by
      intro tail
      rfl) suffix8835
  | decide +kernel

theorem ok_root_8_10_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l suffix8835 = some suffix8862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.l ([0, 643, 643, 643, 643, 643, 3787922370509937154, 643, 17, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 271, 271, 643, 271, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix8862
  | decide +kernel

theorem ok_root_8_10_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r suffix8862 = some suffix8863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_3.l.r ([4049245669595027762] ++ tail) = some tail from by
      intro tail
      rfl) suffix8863
  | decide +kernel

theorem ok_root_8_10_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l suffix8863 = some suffix8864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.l ([2954368986144209990] ++ tail) = some tail from by
      intro tail
      rfl) suffix8864
  | decide +kernel

theorem ok_root_8_10_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r suffix8864 = some suffix8865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_3.l.r ([3481290438999358274] ++ tail) = some tail from by
      intro tail
      rfl) suffix8865
  | decide +kernel

theorem ok_root_8_10_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l suffix8865 = some suffix8890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.l ([0, 643, 643, 11, 643, 643, 643, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix8890
  | decide +kernel

theorem ok_root_8_10_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r suffix8890 = some suffix8891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_3.l.r ([3860701157739469178] ++ tail) = some tail from by
      intro tail
      rfl) suffix8891
  | decide +kernel

theorem ok_root_8_10_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l suffix8891 = some suffix8892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.l ([3152527459917151550] ++ tail) = some tail from by
      intro tail
      rfl) suffix8892
  | decide +kernel

theorem ok_root_8_10_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r suffix8892 = some suffix8893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_3.l.r ([3562671908719696754] ++ tail) = some tail from by
      intro tail
      rfl) suffix8893
  | decide +kernel

theorem ok_root_8_10_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l suffix8893 = some suffix8926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.l ([0, 271, 271, 271, 17, 11, 643, 643, 643, 271, 271, 271, 271, 11, 11, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 11, 11, 271, 271] ++ tail) = some tail from by
      intro tail
      rfl) suffix8926
  | decide +kernel

theorem ok_root_8_10_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r suffix8926 = some suffix8957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_3.l.r ([0, 3823951124621171162, 17, 3806139018970667434, 3815392517277358394, 3616424756229708610, 17, 951, 951, 951, 951, 951, 951, 951, 951, 271, 4022888125113047002, 271, 17, 271, 3986982456157804506, 643, 3806358946923419978, 271, 951, 271, 951, 271, 951, 271, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix8957
  | decide +kernel

theorem ok_root_8_10_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l suffix8957 = some suffix8989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.l ([0, 643, 17, 17, 643, 643, 643, 643, 17, 17, 17, 17, 643, 643, 643, 17, 271, 271, 17, 17, 271, 643, 643, 643, 271, 271, 17, 17, 271, 271, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix8989
  | decide +kernel

theorem ok_root_8_10_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r suffix8989 = some suffix8990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_3.l.r ([3107491227798231810] ++ tail) = some tail from by
      intro tail
      rfl) suffix8990
  | decide +kernel

theorem ok_root_8_10_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l suffix8990 = some suffix9023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix9023
  | decide +kernel

theorem ok_root_8_10_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r suffix9023 = some suffix9056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_3.l.r ([0, 11, 3797536439768455442, 643, 3652972556794731074, 11, 21, 11, 3635116487884151306, 11, 3833354053413247322, 11, 3625634214008855274, 11, 11, 11, 11, 643, 3951067991109539794, 643, 3779460485812853042, 11, 3924151929214605266, 11, 643, 11, 4032035984504788930, 11, 951, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix9056
  | decide +kernel

theorem ok_root_8_10_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l suffix9056 = some suffix9089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 271, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix9089
  | decide +kernel

theorem ok_root_8_10_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r suffix9089 = some suffix9090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_3.l.r ([3386714482045967322] ++ tail) = some tail from by
      intro tail
      rfl) suffix9090
  | decide +kernel

theorem ok_root_8_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_3.l suffix8764 = some suffix9090 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.r T4_10.l T5_3.l suffix8765 = some suffix9090
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8835)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8766)
            · exact ok_root_8_10_3_b4_b0
            · exact ok_root_8_10_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
            · exact ok_root_8_10_3_b4_b2
            · exact ok_root_8_10_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8769)
            · exact ok_root_8_10_3_b4_b4
            · exact ok_root_8_10_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8771)
            · exact ok_root_8_10_3_b4_b6
            · exact ok_root_8_10_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
            · exact ok_root_8_10_3_b4_b8
            · exact ok_root_8_10_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8805)
            · exact ok_root_8_10_3_b4_b10
            · exact ok_root_8_10_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8832)
            · exact ok_root_8_10_3_b4_b12
            · exact ok_root_8_10_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8834)
            · exact ok_root_8_10_3_b4_b14
            · exact ok_root_8_10_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8862)
            · exact ok_root_8_10_3_b4_b16
            · exact ok_root_8_10_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8864)
            · exact ok_root_8_10_3_b4_b18
            · exact ok_root_8_10_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8890)
            · exact ok_root_8_10_3_b4_b20
            · exact ok_root_8_10_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_8_10_3_b4_b22
            · exact ok_root_8_10_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
            · exact ok_root_8_10_3_b4_b24
            · exact ok_root_8_10_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8989)
            · exact ok_root_8_10_3_b4_b26
            · exact ok_root_8_10_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9023)
            · exact ok_root_8_10_3_b4_b28
            · exact ok_root_8_10_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
            · exact ok_root_8_10_3_b4_b30
            · exact ok_root_8_10_3_b4_b31

theorem ok_root_8_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_3.r suffix9090 = some suffix9097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_3.r ([0, 3850585200904304962, 3995175334872881562, 4364365556590057274, 3598383857805982226, 4085872137250805762, 3742842101981780570] ++ tail) = some tail from by
      intro tail
      rfl) suffix9097
  | decide +kernel

theorem ok_root_8_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_3.l suffix9097 = some suffix9104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_3.l ([0, 17, 2711174400300686646, 2224785271337594078, 17, 2314857203839077758, 2864296701975125102] ++ tail) = some tail from by
      intro tail
      rfl) suffix9104
  | decide +kernel

theorem ok_root_8_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_3.r suffix9104 = some suffix9105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_3.r ([3080469578410683106] ++ tail) = some tail from by
      intro tail
      rfl) suffix9105
  | decide +kernel

theorem ok_root_8_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_3.l suffix9105 = some suffix9257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_3.l ([0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1846481881196014798, 951, 17, 951, 17, 17, 17, 17, 1148423187746147694, 951, 17, 951, 2801245654756550906, 17, 17, 1576265809233369426, 1612302814220098058, 2350885065441552434, 17, 17, 1810454814282716198, 2657130990541375010, 17, 0, 271, 271, 271, 17, 271, 271, 271, 271, 271, 951, 17, 17, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 0, 951, 17, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 271, 271, 271, 951, 271, 951, 271, 951, 271, 951, 271, 951, 0, 17, 17, 17, 17, 17, 17, 17, 951, 17, 17, 271, 271, 17, 271, 271, 17, 17, 271, 17, 271, 271, 17, 17, 2422943638001429018, 914597415468660410, 1927547258848859218, 0, 248591117744864154, 707430909501659930, 337959775246966238, 17, 302836408605735858, 951, 365104337924873726, 951, 348483775925058194, 951, 951, 271, 271, 271, 328952807920671814, 271, 271, 271, 271, 493276571826649266, 951, 42124832443202402, 951, 2157270804725231862, 878207987166124970, 1828468015162239410] ++ tail) = some tail from by
      intro tail
      rfl) suffix9257
  | decide +kernel

theorem ok_root_8_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_3.r suffix9257 = some suffix9263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_3.r ([0, 17, 2846281496747321050, 3670441224626996442, 3143519407471903302, 2458972289302145106] ++ tail) = some tail from by
      intro tail
      rfl) suffix9263
  | decide +kernel

theorem ok_root_8_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_3.l suffix9263 = some suffix9264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_3.l ([1900526063673993906] ++ tail) = some tail from by
      intro tail
      rfl) suffix9264
  | decide +kernel

theorem ok_root_8_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_3.r suffix9264 = some suffix9264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9264
  | decide +kernel

theorem ok_root_8_10_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.l suffix9265 = some suffix9298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.l ([0, 1945561030081916166, 17, 17, 17, 11, 2404928621418908782, 1954568332365393238, 17, 1405128418003643798, 951, 17, 17, 1369160936021749214, 1936553607656738014, 1522222261583826406, 1936553925299588366, 1003, 951, 1882510772653714782, 951, 11, 11, 1882510669633195414, 951, 951, 951, 1360092674998627830, 951, 11, 11, 1324063684798443086, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix9298
  | decide +kernel

theorem ok_root_8_10_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.r suffix9298 = some suffix9328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.l T5_3.l.r ([0, 951, 17, 17, 2783231445199563738, 3089476580495022970, 17, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix9328
  | decide +kernel

theorem ok_root_8_10_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.l suffix9328 = some suffix9329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.l ([2143719696868863046] ++ tail) = some tail from by
      intro tail
      rfl) suffix9329
  | decide +kernel

theorem ok_root_8_10_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.r suffix9329 = some suffix9330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_10.l.r T5_3.l.r ([2612094461741239082] ++ tail) = some tail from by
      intro tail
      rfl) suffix9330
  | decide +kernel

theorem ok_root_8_10_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.l suffix9330 = some suffix9362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 1945561004370726214, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix9362
  | decide +kernel

theorem ok_root_8_10_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.r suffix9362 = some suffix9394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.l T5_3.l.r ([0, 11, 3251606244397915026, 2666137837708069966, 17, 11, 3440757523236461482, 11, 2485993251645410382, 2918339356811844522, 2341878252413897878, 2666137820553407518, 11, 3089476142693620698, 11, 2774224220233628734, 11, 951, 11, 951, 11, 11, 11, 11, 11, 951, 11, 951, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix9394
  | decide +kernel

theorem ok_root_8_10_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.l suffix9394 = some suffix9395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.l ([2260812952349027622] ++ tail) = some tail from by
      intro tail
      rfl) suffix9395
  | decide +kernel

theorem ok_root_8_10_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.r suffix9395 = some suffix9396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.r T4_10.l.r T5_3.l.r ([2810252690868988890] ++ tail) = some tail from by
      intro tail
      rfl) suffix9396
  | decide +kernel

theorem ok_root_8_10_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.l suffix9396 = some suffix9397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.r T3_8.r.l T4_10.l.l T5_3.l.l ([1792850783938656970] ++ tail) = some tail from by
      intro tail
      rfl) suffix9397
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
