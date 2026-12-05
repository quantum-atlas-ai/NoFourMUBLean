import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1597 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l ([2787046479283004286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_2_3_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1598 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r ([3565755798597329054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_2_3_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1599 = some suffix1632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l ([0, 147, 267, 147, 147, 147, 147, 147, 147, 267, 267, 147, 147, 147, 147, 147, 147, 267, 267, 147, 267, 147, 267, 147, 147, 267, 267, 147, 267, 147, 267, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1632
  | decide +kernel

theorem ok_root_2_3_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix1632 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r ([0, 267, 267, 219, 219, 267, 267, 147, 219, 267, 267, 267, 267, 267, 267, 147, 267, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 147, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_2_3_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix1665 = some suffix1697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l ([0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1697
  | decide +kernel

theorem ok_root_2_3_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix1697 = some suffix1730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 147, 219, 147, 219, 267, 219, 147, 219, 147, 219, 147, 147, 219, 219, 219, 219, 147, 219, 147, 219, 267, 3817522366220525574, 3309208949419438310, 219, 147, 267, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1730
  | decide +kernel

theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_6.r suffix882 = some suffix1730 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_3.r T5_6.r suffix883 = some suffix1730
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_2_3_6_b7_b0
            · exact ok_root_2_3_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
            · exact ok_root_2_3_6_b7_b2
            · exact ok_root_2_3_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_2_3_6_b7_b4
            · exact ok_root_2_3_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
            · exact ok_root_2_3_6_b7_b6
            · exact ok_root_2_3_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1168)
            · exact ok_root_2_3_6_b7_b8
            · exact ok_root_2_3_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_2_3_6_b7_b10
            · exact ok_root_2_3_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
            · exact ok_root_2_3_6_b7_b12
            · exact ok_root_2_3_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
            · exact ok_root_2_3_6_b7_b14
            · exact ok_root_2_3_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_2_3_6_b7_b16
            · exact ok_root_2_3_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
            · exact ok_root_2_3_6_b7_b18
            · exact ok_root_2_3_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
            · exact ok_root_2_3_6_b7_b20
            · exact ok_root_2_3_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_2_3_6_b7_b22
            · exact ok_root_2_3_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
            · exact ok_root_2_3_6_b7_b24
            · exact ok_root_2_3_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_2_3_6_b7_b26
            · exact ok_root_2_3_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
            · exact ok_root_2_3_6_b7_b28
            · exact ok_root_2_3_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_2_3_6_b7_b30
            · exact ok_root_2_3_6_b7_b31

theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_6.l suffix1730 = some suffix1731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_6.l ([2940846827689268930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1731
  | decide +kernel

theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_6.r suffix1731 = some suffix1732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_6.r ([4053235584066850910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1732
  | decide +kernel

theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_6.l suffix1732 = some suffix1732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1732
  | decide +kernel

theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_6.r suffix1732 = some suffix1733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_6.r ([3426205782958482366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1733
  | decide +kernel

theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_6.l suffix1733 = some suffix1736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_6.l ([0, 5, 3998162936148964714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1736
  | decide +kernel

theorem ok_root_2_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_6.r suffix1736 = some suffix1742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_6.r ([0, 5, 5, 3971040183232233950, 4609725021543563862, 4609171382853296438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1742
  | decide +kernel

theorem ok_root_2_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_6.l suffix1742 = some suffix1747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_6.l ([0, 5, 1724232152511749382, 2958051324141586218, 2363664134020278298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1747
  | decide +kernel

theorem ok_root_2_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_6.r suffix1747 = some suffix1774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_6.r ([0, 5, 3853524380857672770, 2705612250740615050, 3281778333953320226, 3362438980015495530, 4339060418099508698, 2687496697496140218, 3583202850023540306, 3390141801689056142, 3952788290002108662, 3011865821088867482, 3493526680904426110, 0, 3236847890888156298, 147, 267, 147, 147, 3453135021842825758, 267, 147, 147, 4609768641198678150, 3128897838782653754, 3817583544031887974, 3682405186617164842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1774
  | decide +kernel

theorem ok_root_2_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_6.l suffix1774 = some suffix1775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_6.l ([2832761212317081694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1775
  | decide +kernel

theorem ok_root_2_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_6.r suffix1775 = some suffix1778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_6.r ([0, 17, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1778
  | decide +kernel

theorem ok_root_2_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_6.l suffix1778 = some suffix1779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_6.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1779
  | decide +kernel

theorem ok_root_2_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_6.r suffix1779 = some suffix1783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_6.r ([0, 17, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1783
  | decide +kernel

theorem ok_root_2_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_6.l suffix1783 = some suffix1788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_6.l ([0, 17, 2678760141766750806, 17, 3719090488644833286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1788
  | decide +kernel

theorem ok_root_2_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_6.r suffix1788 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_6.r ([0, 3380841568019992582, 3601034225176907782, 3601193069119582214, 3816846796562599942, 3637554955099836422, 3745201769306587142, 4557640757423346266, 4005997517625843718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_2_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_6.l suffix1797 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_6.l ([0, 17, 1931733963122807726, 1229479906828432778, 17, 3166026523408601182, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_2_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_6.r suffix1804 = some suffix1839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_6.r ([0, 3174058168589733894, 3511225763291680774, 2931303039404568582, 3407924056089243654, 3218971619955142662, 3628064704522735622, 2652071731207860478, 3416817322218262534, 3511783520898052102, 3673407675874463750, 17, 3610611938376216582, 0, 267, 267, 267, 267, 267, 267, 147, 267, 267, 267, 267, 147, 147, 3862242565670662150, 3408561085403992070, 3700508335178780678, 3502289104085143558, 3709480869131841542, 3763207534487474182, 3565699507456339974, 3682397488657240070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1839
  | decide +kernel

theorem ok_root_2_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_6.l suffix1839 = some suffix1840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_6.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1840
  | decide +kernel

theorem ok_root_2_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_6.r suffix1840 = some suffix1841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_6.r ([3583823901041876998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1841
  | decide +kernel

theorem ok_root_2_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_6.l suffix1841 = some suffix1841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1841
  | decide +kernel

theorem ok_root_2_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_6.r suffix1841 = some suffix1842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_6.r ([3772982953922986062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1842
  | decide +kernel

theorem ok_root_2_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_6.l suffix1842 = some suffix1843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_6.l ([4611382885861876094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1843
  | decide +kernel

theorem ok_root_2_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_6.r suffix1843 = some suffix1846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_6.r ([0, 4321679680196984838, 4222213799671431174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1846
  | decide +kernel

theorem ok_root_2_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_6.l suffix1846 = some suffix1848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_6.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1848
  | decide +kernel

theorem ok_root_2_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_6.r suffix1848 = some suffix1859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_6.r ([0, 17, 3844649525581873158, 3763813027039711294, 4151026043902091270, 4114487588917444614, 3592812580398072254, 3979774883183751174, 3898665929338904998, 3907339941464551430, 3853542650069282822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1859
  | decide +kernel

theorem ok_root_2_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_3.v).add T5_6.v) T1_7 T2_4 T3_2 T4_3 T5_6 suffix33 = some suffix1859 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_2 T4_3 T5_6 suffix34 = some suffix1859
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1774)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
            · exact ok_root_2_3_6_b0
            · exact ok_root_2_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix125)
            · exact ok_root_2_3_6_b2
            · exact ok_root_2_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix312)
            · exact ok_root_2_3_6_b4
            · exact ok_root_2_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
            · exact ok_root_2_3_6_b6
            · exact ok_root_2_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1731)
            · exact ok_root_2_3_6_b8
            · exact ok_root_2_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
            · exact ok_root_2_3_6_b10
            · exact ok_root_2_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
            · exact ok_root_2_3_6_b12
            · exact ok_root_2_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
            · exact ok_root_2_3_6_b14
            · exact ok_root_2_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1775)
            · exact ok_root_2_3_6_b16
            · exact ok_root_2_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1779)
            · exact ok_root_2_3_6_b18
            · exact ok_root_2_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1788)
            · exact ok_root_2_3_6_b20
            · exact ok_root_2_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_2_3_6_b22
            · exact ok_root_2_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1840)
            · exact ok_root_2_3_6_b24
            · exact ok_root_2_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1841)
            · exact ok_root_2_3_6_b26
            · exact ok_root_2_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
            · exact ok_root_2_3_6_b28
            · exact ok_root_2_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
            · exact ok_root_2_3_6_b30
            · exact ok_root_2_3_6_b31

theorem ok_root_2_3_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_7.l suffix1860 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_7.l ([0, 3942938001321377798, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_2_3_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_7.r suffix1863 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_2_3_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_7.l suffix1863 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_7.l ([0, 3781256444258172934, 1, 3655533345568063494, 1, 3988614957412892678, 3637545112120762670, 1, 1, 1, 3673582911060209670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_2_3_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_7.r suffix1874 = some suffix1875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1875
  | decide +kernel

theorem ok_root_2_3_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_7.l suffix1875 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_7.l ([0, 4446497327370371078, 4607620619970683454, 4607638049015464206, 4608854994422866062, 4607936669983105814, 3852734479033253894, 4212380858166648838, 3996963587198967814, 4410600342503874566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_2_3_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_7.r suffix1885 = some suffix1885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1885
  | decide +kernel

theorem ok_root_2_3_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix1886 = some suffix1918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1918
  | decide +kernel

theorem ok_root_2_3_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix1918 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.r ([4059679850840621062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_2_3_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix1919 = some suffix1952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1952
  | decide +kernel

theorem ok_root_2_3_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix1952 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.r ([3871011940497997830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_2_3_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix1953 = some suffix1986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1986
  | decide +kernel

theorem ok_root_2_3_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix1986 = some suffix1987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.r ([4572171617884987398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1987
  | decide +kernel

theorem ok_root_2_3_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix1987 = some suffix2020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2020
  | decide +kernel

theorem ok_root_2_3_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2020 = some suffix2021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.r ([4203654258377916422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2021
  | decide +kernel

theorem ok_root_2_3_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2021 = some suffix2022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.l ([4438394687465848838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2022
  | decide +kernel

theorem ok_root_2_3_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2022 = some suffix2023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.r ([4239955309535657990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2023
  | decide +kernel

theorem ok_root_2_3_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2023 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.l ([3952577183929041110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_2_3_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2024 = some suffix2025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.r ([4051296165187788806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2025
  | decide +kernel

theorem ok_root_2_3_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2025 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.l ([0, 219, 4608173537672995502, 219, 219, 4607628703865906402, 21, 219, 219, 5, 4500794283578745790, 4608713754792157838, 21, 4608208421950125322, 4608164604400632806, 219, 4608573553454137478, 219, 219, 4608138610584019510, 21, 219, 219, 4608801809926799774, 219, 4609074231070875734, 21, 4608661209826968102, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_2_3_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2054 = some suffix2055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.r ([4608371483874566374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2055
  | decide +kernel

theorem ok_root_2_3_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2055 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_2_3_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2088 = some suffix2089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.r ([4491972007573323782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2089
  | decide +kernel

theorem ok_root_2_3_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix2089 = some suffix2090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.l ([3726985120912982022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2090
  | decide +kernel

theorem ok_root_2_3_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix2090 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_2_3_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix2091 = some suffix2092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.l ([3610242940597792774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2092
  | decide +kernel

theorem ok_root_2_3_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix2092 = some suffix2093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2093
  | decide +kernel

theorem ok_root_2_3_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix2093 = some suffix2125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 219, 219, 4059460694699118598, 219, 219, 1, 1, 219, 219, 267, 1, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2125
  | decide +kernel

theorem ok_root_2_3_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix2125 = some suffix2126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.r ([3969520317708058630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2126
  | decide +kernel

theorem ok_root_2_3_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix2126 = some suffix2159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2159
  | decide +kernel

theorem ok_root_2_3_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2159 = some suffix2160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.r ([3816802155536379910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2160
  | decide +kernel

theorem ok_root_2_3_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2160 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.l ([3889228597515051014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_2_3_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2161 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_2_3_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2162 = some suffix2163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.l ([3781475994178650118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2163
  | decide +kernel

theorem ok_root_2_3_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2163 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_2_3_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2164 = some suffix2189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.l ([0, 4356855638847537158, 21, 219, 219, 267, 21, 219, 219, 21, 4303269200562520070, 4276089496353210374, 21, 4591007356248571910, 21, 1, 219, 219, 267, 219, 219, 4042183816178876422, 21, 4221985049914646534, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2189
  | decide +kernel

theorem ok_root_2_3_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2189 = some suffix2190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.r ([4113687913327001606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2190
  | decide +kernel

theorem ok_root_2_3_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2190 = some suffix2223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2223
  | decide +kernel

theorem ok_root_2_3_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2223 = some suffix2224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.r ([3960987304678318086] ++ tail) = some tail from by
      intro tail
      rfl) suffix2224
  | decide +kernel

theorem ok_root_2_3_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_7.l suffix1885 = some suffix2224 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_3.r T5_7.l suffix1886 = some suffix2224
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1918)
            · exact ok_root_2_3_7_b6_b0
            · exact ok_root_2_3_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1952)
            · exact ok_root_2_3_7_b6_b2
            · exact ok_root_2_3_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_2_3_7_b6_b4
            · exact ok_root_2_3_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2020)
            · exact ok_root_2_3_7_b6_b6
            · exact ok_root_2_3_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
            · exact ok_root_2_3_7_b6_b8
            · exact ok_root_2_3_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
            · exact ok_root_2_3_7_b6_b10
            · exact ok_root_2_3_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
            · exact ok_root_2_3_7_b6_b12
            · exact ok_root_2_3_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
            · exact ok_root_2_3_7_b6_b14
            · exact ok_root_2_3_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
            · exact ok_root_2_3_7_b6_b16
            · exact ok_root_2_3_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2092)
            · exact ok_root_2_3_7_b6_b18
            · exact ok_root_2_3_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
            · exact ok_root_2_3_7_b6_b20
            · exact ok_root_2_3_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
            · exact ok_root_2_3_7_b6_b22
            · exact ok_root_2_3_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
            · exact ok_root_2_3_7_b6_b24
            · exact ok_root_2_3_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2163)
            · exact ok_root_2_3_7_b6_b26
            · exact ok_root_2_3_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_2_3_7_b6_b28
            · exact ok_root_2_3_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_2_3_7_b6_b30
            · exact ok_root_2_3_7_b6_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
