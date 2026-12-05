import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_11.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_5_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.l suffix3679 = some suffix3680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.l ([899507006715459666] ++ tail) = some tail from by
      intro tail
      rfl) suffix3680
  | decide +kernel

theorem ok_root_10_5_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.r suffix3680 = some suffix3681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.r ([484639245365934658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3681
  | decide +kernel

theorem ok_root_10_5_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.l suffix3681 = some suffix3682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.l ([899730886021347746] ++ tail) = some tail from by
      intro tail
      rfl) suffix3682
  | decide +kernel

theorem ok_root_10_5_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.r suffix3682 = some suffix3683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.r ([511924339231161138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3683
  | decide +kernel

theorem ok_root_10_5_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_7.l suffix3156 = some suffix3683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_11.r T3_10.r T4_5.r T5_7.l suffix3157 = some suffix3683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
            · exact ok_root_10_5_7_b14_b0
            · exact ok_root_10_5_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
            · exact ok_root_10_5_7_b14_b2
            · exact ok_root_10_5_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
            · exact ok_root_10_5_7_b14_b4
            · exact ok_root_10_5_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_10_5_7_b14_b6
            · exact ok_root_10_5_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_10_5_7_b14_b8
            · exact ok_root_10_5_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3392)
            · exact ok_root_10_5_7_b14_b10
            · exact ok_root_10_5_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3426)
            · exact ok_root_10_5_7_b14_b12
            · exact ok_root_10_5_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
            · exact ok_root_10_5_7_b14_b14
            · exact ok_root_10_5_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
            · exact ok_root_10_5_7_b14_b16
            · exact ok_root_10_5_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_10_5_7_b14_b18
            · exact ok_root_10_5_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_10_5_7_b14_b20
            · exact ok_root_10_5_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
            · exact ok_root_10_5_7_b14_b22
            · exact ok_root_10_5_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
            · exact ok_root_10_5_7_b14_b24
            · exact ok_root_10_5_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
            · exact ok_root_10_5_7_b14_b26
            · exact ok_root_10_5_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
            · exact ok_root_10_5_7_b14_b28
            · exact ok_root_10_5_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_10_5_7_b14_b30
            · exact ok_root_10_5_7_b14_b31

theorem ok_root_10_5_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_7.r suffix3683 = some suffix3804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_7.r ([0, 5001625839927038, 4518034340904878, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 611, 727, 727, 727, 611, 727, 727, 727, 140171007023865854, 6149292309699806, 6456725942975894, 6043601863384558, 0, 727, 727, 727, 727, 727, 611, 727, 727, 727, 727, 79473703443757418, 727, 727, 611, 5902984734948598, 611, 727, 611, 611, 727, 611, 611, 727, 611, 611, 727, 6123569406467182, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 611, 727, 727, 727, 611, 727, 611, 727, 611, 727, 727, 727, 611, 727, 611, 727, 6422284247678254, 6932440379407106, 21, 7169569709775802, 6800365974141974, 337889568499933182, 17, 527858411174133758, 581374185129385982, 140949194478190046, 204403797047377494, 5691423152095046, 792764497713429530, 41703533619183102, 1004749484350824446, 42116533203238582, 141855526429391826, 6343055044910246, 187172636768337006, 6606585556032806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3804
  | decide +kernel

theorem ok_root_10_5_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_7.l suffix3804 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_7.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_10_5_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_7.r suffix3805 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_10_5_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_7.l suffix3805 = some suffix3806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3806
  | decide +kernel

theorem ok_root_10_5_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_7.r suffix3806 = some suffix3806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3806
  | decide +kernel

theorem ok_root_10_5_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_7.l suffix3806 = some suffix3807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_7.l ([2972381653373651262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3807
  | decide +kernel

theorem ok_root_10_5_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_7.r suffix3807 = some suffix3807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3807
  | decide +kernel

theorem ok_root_10_5_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_7.l suffix3807 = some suffix3808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_7.l ([3801042747435510998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3808
  | decide +kernel

theorem ok_root_10_5_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_7.r suffix3808 = some suffix3809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_7.r ([1621301443149012646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3809
  | decide +kernel

theorem ok_root_10_5_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_7.l suffix3809 = some suffix3810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_7.l ([2666138290242714162] ++ tail) = some tail from by
      intro tail
      rfl) suffix3810
  | decide +kernel

theorem ok_root_10_5_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_7.r suffix3810 = some suffix3811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_7.r ([2098684480388815850] ++ tail) = some tail from by
      intro tail
      rfl) suffix3811
  | decide +kernel

theorem ok_root_10_5_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_7.l suffix3811 = some suffix3818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_7.l ([0, 3000160180978269414, 2269820562139172350, 2162437213683474430, 9, 2136370961295490010, 2119147695761521798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3818
  | decide +kernel

theorem ok_root_10_5_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_7.r suffix3818 = some suffix3819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_7.r ([1900525752344502102] ++ tail) = some tail from by
      intro tail
      rfl) suffix3819
  | decide +kernel

theorem ok_root_10_5_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_7.l suffix3819 = some suffix3826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_7.l ([0, 1514688517479856498, 17, 5, 5, 1105204307868776946, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3826
  | decide +kernel

theorem ok_root_10_5_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_7.r suffix3826 = some suffix3827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_7.r ([1130410062397832582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3827
  | decide +kernel

theorem ok_root_10_5_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_7.l suffix3827 = some suffix3844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_7.l ([0, 3572006880836319430, 1041304201713417726, 1416795659272453302, 1014946167454170878, 5, 726847990899145910, 1106187868474112970, 754291380020313446, 3050254038672078622, 2477716674766174518, 1525801885368318514, 2865223492851202970, 5, 5, 1106773220373035570, 754960294811270074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3844
  | decide +kernel

theorem ok_root_10_5_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_7.r suffix3844 = some suffix3855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_7.r ([0, 17, 860966419389284350, 17, 501438993485790894, 708561630211865894, 709053785967689206, 447185352663236366, 420841122806365278, 466211009686666478, 231557730958048718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3855
  | decide +kernel

theorem ok_root_10_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_7.v) T1_9 T2_11 T3_10 T4_5 T5_7 suffix1623 = some suffix3855 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_11 T3_10 T4_5 T5_7 suffix1624 = some suffix3855
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2214)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
            · exact ok_root_10_5_7_b0
            · exact ok_root_10_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
            · exact ok_root_10_5_7_b2
            · exact ok_root_10_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
            · exact ok_root_10_5_7_b4
            · exact ok_root_10_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
            · exact ok_root_10_5_7_b6
            · exact ok_root_10_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
            · exact ok_root_10_5_7_b8
            · exact ok_root_10_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_10_5_7_b10
            · exact ok_root_10_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_10_5_7_b12
            · exact ok_root_10_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
            · exact ok_root_10_5_7_b14
            · exact ok_root_10_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3809)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
            · exact ok_root_10_5_7_b16
            · exact ok_root_10_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3806)
            · exact ok_root_10_5_7_b18
            · exact ok_root_10_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3807)
            · exact ok_root_10_5_7_b20
            · exact ok_root_10_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3808)
            · exact ok_root_10_5_7_b22
            · exact ok_root_10_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_10_5_7_b24
            · exact ok_root_10_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
            · exact ok_root_10_5_7_b26
            · exact ok_root_10_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
            · exact ok_root_10_5_7_b28
            · exact ok_root_10_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3844)
            · exact ok_root_10_5_7_b30
            · exact ok_root_10_5_7_b31

theorem ok_root_10_5_8 : run_root_10_5 T5_8 suffix3855 = some suffix3861 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_8 ([0, 1288036874592193718, 923245218682883862, 5657891612048950, 1648324285782277630, 545179201716576254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3861
  | decide +kernel

theorem ok_root_10_5_9 : run_root_10_5 T5_9 suffix3861 = some suffix3862 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_9 ([14477447971852286] ++ tail) = some tail from by
      intro tail
      rfl) suffix3862
  | decide +kernel

theorem ok_root_10_5_10 : run_root_10_5 T5_10 suffix3862 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_10 ([808522875559485254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_5_11 : run_root_10_5 T5_11 suffix3863 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix741 = some suffix3863 := by
  have h12 : allH [] run_root_10_5 suffix3863 = some suffix3863 := rfl
  have h11 := prepend (f := run_root_10_5) ok_root_10_5_11 h12
  have h10 := prepend (f := run_root_10_5) ok_root_10_5_10 h11
  have h9 := prepend (f := run_root_10_5) ok_root_10_5_9 h10
  have h8 := prepend (f := run_root_10_5) ok_root_10_5_8 h9
  have h7 := prepend (f := run_root_10_5) ok_root_10_5_7 h8
  have h6 := prepend (f := run_root_10_5) ok_root_10_5_6 h7
  have h5 := prepend (f := run_root_10_5) ok_root_10_5_5 h6
  have h4 := prepend (f := run_root_10_5) ok_root_10_5_4 h5
  have h3 := prepend (f := run_root_10_5) ok_root_10_5_3 h4
  have h2 := prepend (f := run_root_10_5) ok_root_10_5_2 h3
  have h1 := prepend (f := run_root_10_5) ok_root_10_5_1 h2
  have h0 := prepend (f := run_root_10_5) ok_root_10_5_0 h1
  exact h0

noncomputable def run_root_10_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_6.v).add v.v) T1_9 T2_11 T3_10 T4_6 v

theorem ok_root_10_6_0 : run_root_10_6 T5_0 suffix3863 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_6_1 : run_root_10_6 T5_1 suffix3863 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_6_2 : run_root_10_6 T5_2 suffix3863 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_6_3 : run_root_10_6 T5_3 suffix3863 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_6_4 : run_root_10_6 T5_4 suffix3863 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_6_5 : run_root_10_6 T5_5 suffix3863 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_6_6 : run_root_10_6 T5_6 suffix3863 = some suffix3929 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_6 ([0, 0, 2857604338101080062, 4537758069215517442, 3129065476813188534, 0, 13, 2084555304308414930, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 1894880752889281490, 13, 1849580873800039394, 0, 9, 0, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 2553370968150886114, 9, 9, 0, 0, 779, 779, 779, 779, 779, 779, 1399, 1399, 1399, 1337565272025839082, 1399, 1399, 779, 779, 1399, 1152574450978256746, 1796562422307633970, 1237641080401009170, 13, 1760903936765204498, 1841968446573074842, 1107599855326329042, 1805455272118590202, 1444674721755601522, 9, 2048491322413735190, 2237202753157569790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3929
  | decide +kernel

theorem ok_root_10_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_6.l T5_7.l suffix3930 = some suffix3967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_6.l T5_7.l ([0, 2469042118205468670, 4050181760913251446, 3742991364283964782, 0, 779, 3098483496059354718, 779, 779, 727, 727, 4113627859396860958, 3625950198443810438, 779, 727, 779, 1748655105116434430, 779, 779, 4230290544238009558, 727, 779, 727, 0, 1, 1801445498307833814, 727, 727, 727, 727, 727, 727, 727, 727, 2632732709295599614, 2496833175316533246, 2225575316957679614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3967
  | decide +kernel

theorem ok_root_10_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_6.l T5_7.r suffix3967 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_6.l T5_7.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_10_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_6.r T5_7.l suffix3969 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_10_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_6.r T5_7.r suffix3969 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_10_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_6.l T5_7.l suffix3969 = some suffix4029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_6.l T5_7.l ([0, 1533150224559676942, 1262015081553633278, 0, 779, 779, 779, 779, 779, 779, 779, 779, 727, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 1, 779, 727, 727, 779, 779, 727, 779, 1, 779, 779, 727, 727, 852587711988776694, 779, 501227776435068542, 779, 1597097820168420646, 1299191742203993766, 1133121505810922502, 817376951038131542, 13, 13, 1542650004386430334, 1235569601458585414, 13, 1060483369868451158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4029
  | decide +kernel

theorem ok_root_10_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_6.l T5_7.r suffix4029 = some suffix4032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_6.l T5_7.r ([0, 942127936032522238, 483521240782970550] ++ tail) = some tail from by
      intro tail
      rfl) suffix4032
  | decide +kernel

theorem ok_root_10_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_6.r T5_7.l suffix4032 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_6.r T5_7.l ([1993511344299330782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_10_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_6.r T5_7.r suffix4033 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_10_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_6.l T5_7.l suffix4033 = some suffix4160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_6.l T5_7.l ([0, 4258429618375334570, 3969090858338229366, 0, 727, 727, 1399, 727, 727, 727, 1399, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 1399, 727, 727, 727, 727, 727, 727, 1399, 727, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 2588748308824649150, 2164332397710036990, 9, 3637117493262981698, 3389735704955157258, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 2435749801236007482, 1949272719772650766, 2570140358720253278, 0, 727, 727, 727, 727, 727, 727, 727, 727, 9, 9, 2942594300517039578, 2093106355562614006] ++ tail) = some tail from by
      intro tail
      rfl) suffix4160
  | decide +kernel

theorem ok_root_10_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_6.l T5_7.r suffix4160 = some suffix4213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_6.l T5_7.r ([0, 3661935547330338174, 0, 727, 727, 727, 727, 727, 727, 727, 727, 1, 1, 3816232722339208654, 3333296181232017278, 3582783841980546734, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 1258033176993546238, 1282057999219281918, 1, 1892379557896818686, 3473923334609071742, 1380354497556152318, 1140801787200036862, 1516060272642494462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4213
  | decide +kernel

theorem ok_root_10_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_6.r T5_7.l suffix4213 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.l T4_6.r T5_7.l ([2399368919977659846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_10_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_6.r T5_7.r suffix4214 = some suffix4215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.l T4_6.r T5_7.r ([1840539996627374078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4215
  | decide +kernel

theorem ok_root_10_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_6.l T5_7.l suffix4215 = some suffix4456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_6.l T5_7.l ([0, 0, 727, 727, 779, 727, 779, 727, 779, 779, 727, 727, 1399, 727, 779, 727, 1399, 727, 779, 727, 779, 727, 779, 727, 779, 779, 611, 611, 1399, 727, 611, 611, 1399, 727, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 611, 727, 727, 727, 611, 727, 727, 727, 1399647521356487838, 0, 799380144756522398, 646530436293106750, 1, 727, 727, 827272555025513534, 727, 727, 1399, 1, 1, 754590439020559422, 727, 727, 727, 727, 872431696517782378, 493671931359059126, 1151698853829270410, 827087837248142462, 0, 727, 727, 727, 727, 727, 611, 1399, 727, 727, 727, 1399, 727, 1044726035188282938, 727, 1399, 727, 611, 611, 1399, 727, 611, 611, 1399, 727, 611, 611, 727, 611, 611, 9, 727, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 611, 727, 727, 727, 611, 611, 727, 727, 611, 727, 727, 727, 611, 611, 727, 727, 1143909963349720002, 602844638532713806, 683839252542257738, 296085525243100050, 873025432251603722, 485372817030642694, 0, 1106825584941365930, 727, 1034068702095072342, 779, 611, 779, 611, 611, 727, 611, 611, 791472456333220482, 611, 611, 0, 727, 727, 727, 727, 727, 727, 745468890590133358, 727, 611, 727, 727, 727, 611, 611, 727, 727, 736294565626739878, 611, 727, 611, 611, 1588649171990502606, 1254780267738340878, 1133517329485462442, 799793560575270110, 13, 1070185459977034902, 1310191614953519906, 0, 611, 611, 727, 727, 611, 611, 727, 727, 611, 611, 727, 727, 611, 611, 727, 727, 611, 611, 727, 611, 611, 727, 727, 611, 611, 727, 611, 611, 611, 727, 1427443217036311606, 971946293720890766, 926954372884069074, 566213438691343362, 1143127060525095762, 800506043531320382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4456
  | decide +kernel

theorem ok_root_10_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_6.l T5_7.r suffix4456 = some suffix4564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_6.l T5_7.r ([0, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 320851227127955454, 628208174250729350, 96853787242552846, 6324673029357166, 493425640963972478, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 6747340106563062, 106819759529426598, 7089975266606774, 7415465068420214, 7011137123785886, 88717400584715518, 7239474681298206, 672610963513065470, 1, 943363390925397838, 466017015132143134, 114182090731224918, 790566459212914046, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 611, 727, 727, 727, 727, 727, 727, 611, 727, 727, 727, 727, 727, 611, 727, 727, 727, 78584705183645518, 547979008738746038, 1, 259502557385194742, 6887673885097390, 457871832381275422, 97223222704995822] ++ tail) = some tail from by
      intro tail
      rfl) suffix4564
  | decide +kernel

theorem ok_root_10_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_6.r T5_7.l suffix4564 = some suffix4565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.l T2_11.r T3_10.r T4_6.r T5_7.l ([1408786661641469486] ++ tail) = some tail from by
      intro tail
      rfl) suffix4565
  | decide +kernel

theorem ok_root_10_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_6.r T5_7.r suffix4565 = some suffix4568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.l T2_11.r T3_10.r T4_6.r T5_7.r ([0, 539336847469903438, 449084535527398590] ++ tail) = some tail from by
      intro tail
      rfl) suffix4568
  | decide +kernel

theorem ok_root_10_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_6.l T5_7.l suffix4568 = some suffix4568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_6.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4568
  | decide +kernel

theorem ok_root_10_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_6.l T5_7.r suffix4568 = some suffix4568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_6.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4568
  | decide +kernel

theorem ok_root_10_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_6.r T5_7.l suffix4568 = some suffix4568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.l T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4568
  | decide +kernel

theorem ok_root_10_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_6.r T5_7.r suffix4568 = some suffix4568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4568
  | decide +kernel

theorem ok_root_10_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_6.l T5_7.l suffix4568 = some suffix4569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_6.l T5_7.l ([1992605346659999166] ++ tail) = some tail from by
      intro tail
      rfl) suffix4569
  | decide +kernel

theorem ok_root_10_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_6.l T5_7.r suffix4569 = some suffix4569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_6.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4569
  | decide +kernel

theorem ok_root_10_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_6.r T5_7.l suffix4569 = some suffix4569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.l T3_10.r T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4569
  | decide +kernel

theorem ok_root_10_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_6.r T5_7.r suffix4569 = some suffix4569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.l T3_10.r T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4569
  | decide +kernel

theorem ok_root_10_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_6.l T5_7.l suffix4569 = some suffix4571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_6.l T5_7.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4571
  | decide +kernel

theorem ok_root_10_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_6.l T5_7.r suffix4571 = some suffix4572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_6.l T5_7.r ([1928888083734183934] ++ tail) = some tail from by
      intro tail
      rfl) suffix4572
  | decide +kernel

theorem ok_root_10_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_6.r T5_7.l suffix4572 = some suffix4572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.l T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4572
  | decide +kernel

theorem ok_root_10_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_6.r T5_7.r suffix4572 = some suffix4572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4572
  | decide +kernel

theorem ok_root_10_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_6.l T5_7.l suffix4572 = some suffix4580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_6.l T5_7.l ([0, 1209216505917185702, 1051854402135727358, 9, 1088560754660998494, 1134023104100563794, 800277387970346102, 1061591676507380846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4580
  | decide +kernel

theorem ok_root_10_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_6.l T5_7.r suffix4580 = some suffix4588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_6.l T5_7.r ([0, 942686160566353918, 763113852932750894, 736549934441954974, 474681535539183470, 520570512250764638, 303940445312908814, 754977466274889022] ++ tail) = some tail from by
      intro tail
      rfl) suffix4588
  | decide +kernel

theorem ok_root_10_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_6.r T5_7.l suffix4588 = some suffix4588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_9.r T2_11.r T3_10.r T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4588
  | decide +kernel

theorem ok_root_10_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_6.r T5_7.r suffix4588 = some suffix4589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_9.r T2_11.r T3_10.r T4_6.r T5_7.r ([1281837049199689510] ++ tail) = some tail from by
      intro tail
      rfl) suffix4589
  | decide +kernel

theorem ok_root_10_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_6.v).add T5_7.v) T1_9 T2_11 T3_10 T4_6 T5_7 suffix3929 = some suffix4589 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_11 T3_10 T4_6 T5_7 suffix3930 = some suffix4589
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
            · exact ok_root_10_6_7_b0
            · exact ok_root_10_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_10_6_7_b2
            · exact ok_root_10_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4029)
            · exact ok_root_10_6_7_b4
            · exact ok_root_10_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_10_6_7_b6
            · exact ok_root_10_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
            · exact ok_root_10_6_7_b8
            · exact ok_root_10_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
            · exact ok_root_10_6_7_b10
            · exact ok_root_10_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4456)
            · exact ok_root_10_6_7_b12
            · exact ok_root_10_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4565)
            · exact ok_root_10_6_7_b14
            · exact ok_root_10_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_10_6_7_b16
            · exact ok_root_10_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_10_6_7_b18
            · exact ok_root_10_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_10_6_7_b20
            · exact ok_root_10_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4569)
            · exact ok_root_10_6_7_b22
            · exact ok_root_10_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
            · exact ok_root_10_6_7_b24
            · exact ok_root_10_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4572)
            · exact ok_root_10_6_7_b26
            · exact ok_root_10_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
            · exact ok_root_10_6_7_b28
            · exact ok_root_10_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
            · exact ok_root_10_6_7_b30
            · exact ok_root_10_6_7_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_11
