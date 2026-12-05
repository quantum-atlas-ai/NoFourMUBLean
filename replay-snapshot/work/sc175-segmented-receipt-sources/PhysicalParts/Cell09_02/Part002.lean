import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_02.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_4_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.l suffix2192 = some suffix2192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2192
  | decide +kernel

theorem ok_root_1_4_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.r suffix2192 = some suffix2192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2192
  | decide +kernel

theorem ok_root_1_4_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.l suffix2192 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.l ([4264914671481174898] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_1_4_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.r suffix2193 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.r ([4571387478480518270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_11.l suffix1919 = some suffix2194 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.r T4_4.l T5_11.l suffix1920 = some suffix2194
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
            · exact ok_root_1_4_11_b4_b0
            · exact ok_root_1_4_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
            · exact ok_root_1_4_11_b4_b2
            · exact ok_root_1_4_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_1_4_11_b4_b4
            · exact ok_root_1_4_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
            · exact ok_root_1_4_11_b4_b6
            · exact ok_root_1_4_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_1_4_11_b4_b8
            · exact ok_root_1_4_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
            · exact ok_root_1_4_11_b4_b10
            · exact ok_root_1_4_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
            · exact ok_root_1_4_11_b4_b12
            · exact ok_root_1_4_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
            · exact ok_root_1_4_11_b4_b14
            · exact ok_root_1_4_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
            · exact ok_root_1_4_11_b4_b16
            · exact ok_root_1_4_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_1_4_11_b4_b18
            · exact ok_root_1_4_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
            · exact ok_root_1_4_11_b4_b20
            · exact ok_root_1_4_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2187)
            · exact ok_root_1_4_11_b4_b22
            · exact ok_root_1_4_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_1_4_11_b4_b24
            · exact ok_root_1_4_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_1_4_11_b4_b26
            · exact ok_root_1_4_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
            · exact ok_root_1_4_11_b4_b28
            · exact ok_root_1_4_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_1_4_11_b4_b30
            · exact ok_root_1_4_11_b4_b31

theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_11.r suffix2194 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_11.r ([0, 3162465440960360446, 3271101003682025470, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 0, 675, 675, 3100069363154644990, 675, 675, 13, 675, 675, 3136089630142009342, 675, 675, 675, 675, 675, 675, 675, 1, 675, 675, 731, 675, 675, 4238973571406863878, 4364766498128436590, 3996205802702732398, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 3618413607956560522, 3491219777796804518, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 4607969965586963718, 0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 3906670371963910730, 3189161926461083646, 2991372497970704382, 3072968926601785342, 4220721678754987310, 3888128207688686694, 3252722408513826486, 3307253306168594134, 4517968324503403718, 4329410601697328286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_1_4_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l suffix2381 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_1_4_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r suffix2414 = some suffix2447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r ([0, 335, 675, 335, 675, 335, 335, 335, 335, 335, 675, 335, 675, 335, 335, 335, 335, 675, 675, 335, 675, 335, 675, 335, 675, 335, 675, 335, 675, 335, 675, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2447
  | decide +kernel

theorem ok_root_1_4_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l suffix2447 = some suffix2480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2480
  | decide +kernel

theorem ok_root_1_4_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r suffix2480 = some suffix2513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r ([0, 335, 731, 723, 731, 335, 335, 335, 731, 335, 731, 335, 731, 335, 335, 335, 335, 723, 731, 723, 731, 335, 731, 335, 731, 335, 723, 723, 723, 335, 335, 335, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix2513
  | decide +kernel

theorem ok_root_1_4_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l suffix2513 = some suffix2544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2544
  | decide +kernel

theorem ok_root_1_4_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r suffix2544 = some suffix2577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 675, 335, 335, 335, 4122280204648912962, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2577
  | decide +kernel

theorem ok_root_1_4_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l suffix2577 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_1_4_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r suffix2600 = some suffix2633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 731, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2633
  | decide +kernel

theorem ok_root_1_4_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l suffix2633 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_1_4_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r suffix2666 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r ([0, 335, 675, 335, 675, 335, 335, 335, 335, 675, 675, 335, 675, 335, 675, 335, 335, 675, 675, 335, 675, 335, 675, 335, 335, 675, 675, 723, 675, 335, 675, 335, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_1_4_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l suffix2699 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 723, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

theorem ok_root_1_4_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r suffix2732 = some suffix2765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r ([0, 335, 731, 335, 723, 335, 335, 335, 335, 335, 731, 723, 723, 335, 335, 335, 335, 335, 723, 723, 723, 335, 335, 335, 335, 723, 723, 723, 723, 335, 335, 335, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix2765
  | decide +kernel

theorem ok_root_1_4_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l suffix2765 = some suffix2798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2798
  | decide +kernel

theorem ok_root_1_4_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r suffix2798 = some suffix2831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 675, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2831
  | decide +kernel

theorem ok_root_1_4_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l suffix2831 = some suffix2864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2864
  | decide +kernel

theorem ok_root_1_4_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r suffix2864 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_1_4_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l suffix2897 = some suffix2925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l ([0, 723, 723, 723, 723, 335, 335, 335, 335, 723, 723, 335, 723, 335, 335, 335, 335, 2468296539888963582, 723, 3616396582828965550, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix2925
  | decide +kernel

theorem ok_root_1_4_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r suffix2925 = some suffix2958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r ([0, 731, 675, 723, 731, 731, 675, 723, 731, 675, 675, 723, 731, 675, 675, 335, 675, 731, 731, 723, 731, 731, 731, 731, 731, 731, 731, 723, 731, 731, 731, 723, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix2958
  | decide +kernel

theorem ok_root_1_4_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l suffix2958 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l ([0, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 335, 335, 335, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_1_4_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r suffix2982 = some suffix3015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r ([0, 723, 731, 723, 723, 723, 731, 723, 723, 723, 723, 723, 723, 335, 723, 723, 723, 723, 731, 723, 723, 723, 731, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3015
  | decide +kernel

theorem ok_root_1_4_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l suffix3015 = some suffix3016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l ([4157196673463876218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3016
  | decide +kernel

theorem ok_root_1_4_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r suffix3016 = some suffix3045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r ([0, 4607573910135765914, 731, 335, 731, 4463933651385399722, 4338035172017166722, 335, 4149257821931231338, 335, 675, 335, 731, 335, 4419099965192468842, 335, 335, 4535129708559285550, 731, 4580508357609126906, 731, 4365003993189702082, 4589172998392503598, 731, 723, 731, 4607785059301161698, 4580992057161439682, 4455067189509953962] ++ tail) = some tail from by
      intro tail
      rfl) suffix3045
  | decide +kernel

theorem ok_root_1_4_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l suffix3045 = some suffix3055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3055
  | decide +kernel

theorem ok_root_1_4_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r suffix3055 = some suffix3084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r ([0, 335, 731, 723, 731, 335, 3996443298116302714, 3879604794737055402, 335, 335, 335, 723, 335, 335, 335, 335, 723, 731, 723, 731, 4167210647756003506, 723, 723, 723, 723, 723, 4248284237041096834, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3084
  | decide +kernel

theorem ok_root_1_4_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l suffix3084 = some suffix3117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l ([0, 723, 723, 723, 723, 335, 335, 335, 335, 723, 723, 723, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3117
  | decide +kernel

theorem ok_root_1_4_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r suffix3117 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r ([0, 675, 675, 723, 675, 675, 675, 335, 675, 899, 675, 723, 723, 675, 675, 723, 675, 731, 731, 723, 723, 3697602250679852742, 731, 723, 723, 899, 731, 723, 723, 899, 899, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_1_4_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l suffix3150 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l ([0, 723, 723, 723, 723, 335, 335, 335, 335, 723, 723, 723, 723, 335, 335, 723, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_1_4_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r suffix3183 = some suffix3216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r ([0, 723, 723, 723, 723, 335, 723, 335, 723, 723, 723, 723, 723, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3216
  | decide +kernel

theorem ok_root_1_4_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l suffix3216 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 4544137285519457486, 723, 723, 335, 4580183760464469182, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_1_4_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r suffix3240 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r ([0, 335, 675, 335, 335, 335, 675, 335, 335, 899, 675, 335, 675, 335, 675, 335, 335, 4607231497475194126, 4589357707588271390, 723, 731, 4607714896614726346, 4607820338045098698, 4608048899318266266, 4545121589724608922, 899, 899, 723, 723, 4607758962870147762, 4607855608207497914, 723, 4608172018733382018] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_1_4_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l suffix3273 = some suffix3293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 723, 723, 723, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix3293
  | decide +kernel

theorem ok_root_1_4_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r suffix3293 = some suffix3326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 723, 723, 723, 335, 723, 335, 723, 723, 723, 723, 723, 335, 723, 335, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix3326
  | decide +kernel

theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_11.l suffix2380 = some suffix3326 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.r T4_4.r T5_11.l suffix2381 = some suffix3326
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_1_4_11_b6_b0
            · exact ok_root_1_4_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2480)
            · exact ok_root_1_4_11_b6_b2
            · exact ok_root_1_4_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
            · exact ok_root_1_4_11_b6_b4
            · exact ok_root_1_4_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_1_4_11_b6_b6
            · exact ok_root_1_4_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_1_4_11_b6_b8
            · exact ok_root_1_4_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2732)
            · exact ok_root_1_4_11_b6_b10
            · exact ok_root_1_4_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2798)
            · exact ok_root_1_4_11_b6_b12
            · exact ok_root_1_4_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_1_4_11_b6_b14
            · exact ok_root_1_4_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3084)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
            · exact ok_root_1_4_11_b6_b16
            · exact ok_root_1_4_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
            · exact ok_root_1_4_11_b6_b18
            · exact ok_root_1_4_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
            · exact ok_root_1_4_11_b6_b20
            · exact ok_root_1_4_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_1_4_11_b6_b22
            · exact ok_root_1_4_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_1_4_11_b6_b24
            · exact ok_root_1_4_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_1_4_11_b6_b26
            · exact ok_root_1_4_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3240)
            · exact ok_root_1_4_11_b6_b28
            · exact ok_root_1_4_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_1_4_11_b6_b30
            · exact ok_root_1_4_11_b6_b31

theorem ok_root_1_4_11_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l suffix3327 = some suffix3360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l ([0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 731, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3360
  | decide +kernel

theorem ok_root_1_4_11_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r suffix3360 = some suffix3393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r ([0, 675, 731, 731, 731, 675, 731, 731, 731, 675, 731, 675, 731, 675, 731, 675, 731, 731, 731, 731, 731, 675, 731, 731, 731, 675, 731, 731, 731, 675, 731, 675, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3393
  | decide +kernel

theorem ok_root_1_4_11_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l suffix3393 = some suffix3426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 675, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3426
  | decide +kernel

theorem ok_root_1_4_11_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r suffix3426 = some suffix3453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3453
  | decide +kernel

theorem ok_root_1_4_11_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l suffix3453 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l ([0, 675, 675, 675, 675, 675, 675, 13, 13, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 731, 675, 13, 731, 731, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_1_4_11_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r suffix3486 = some suffix3487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r ([3380074671812569378] ++ tail) = some tail from by
      intro tail
      rfl) suffix3487
  | decide +kernel

theorem ok_root_1_4_11_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.l suffix3487 = some suffix3519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.l ([0, 731, 731, 731, 731, 13, 13, 13, 731, 731, 731, 731, 335, 731, 13, 13, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3519
  | decide +kernel

theorem ok_root_1_4_11_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.r suffix3519 = some suffix3520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.r ([3200194569818703882] ++ tail) = some tail from by
      intro tail
      rfl) suffix3520
  | decide +kernel

theorem ok_root_1_4_11_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.l suffix3520 = some suffix3553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.l ([0, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3553
  | decide +kernel

theorem ok_root_1_4_11_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.r suffix3553 = some suffix3585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.r ([0, 675, 731, 675, 731, 675, 675, 675, 731, 675, 675, 731, 675, 675, 675, 3413724730456144518, 675, 731, 675, 731, 675, 675, 675, 731, 675, 731, 675, 731, 675, 675, 675, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3585
  | decide +kernel

theorem ok_root_1_4_11_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.l suffix3585 = some suffix3618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.l ([0, 675, 731, 731, 731, 675, 675, 731, 731, 731, 731, 731, 731, 675, 675, 731, 731, 731, 731, 731, 731, 675, 675, 731, 731, 731, 731, 731, 731, 675, 675, 723, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3618
  | decide +kernel

theorem ok_root_1_4_11_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.r suffix3618 = some suffix3649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.r ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3649
  | decide +kernel

theorem ok_root_1_4_11_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.l suffix3649 = some suffix3682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.l ([0, 675, 675, 675, 675, 675, 675, 335, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix3682
  | decide +kernel

theorem ok_root_1_4_11_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.r suffix3682 = some suffix3715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.r ([0, 675, 675, 675, 13, 675, 13, 675, 13, 675, 675, 675, 3699874225821341314, 675, 13, 675, 13, 675, 675, 675, 731, 675, 13, 675, 13, 675, 675, 675, 675, 675, 675, 675, 3861704745025976114] ++ tail) = some tail from by
      intro tail
      rfl) suffix3715
  | decide +kernel

theorem ok_root_1_4_11_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.l suffix3715 = some suffix3748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.l ([0, 335, 675, 731, 731, 335, 3690911007358833986, 335, 13, 675, 675, 3610347591854830222, 731, 335, 3726974988733158650, 335, 3646103709713363986, 675, 675, 731, 731, 335, 731, 335, 731, 675, 675, 731, 731, 335, 675, 335, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3748
  | decide +kernel

theorem ok_root_1_4_11_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.r suffix3748 = some suffix3780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.r ([0, 731, 731, 731, 731, 13, 13, 13, 731, 3583026926441354586, 731, 13, 3681947788518896970, 13, 13, 13, 731, 731, 731, 731, 731, 731, 731, 731, 675, 731, 731, 731, 731, 13, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3780
  | decide +kernel

theorem ok_root_1_4_11_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l suffix3780 = some suffix3813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l ([0, 675, 731, 731, 731, 675, 675, 731, 731, 675, 675, 675, 731, 675, 675, 675, 675, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3813
  | decide +kernel

theorem ok_root_1_4_11_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r suffix3813 = some suffix3843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 675, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3843
  | decide +kernel

theorem ok_root_1_4_11_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l suffix3843 = some suffix3876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 723, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3876
  | decide +kernel

theorem ok_root_1_4_11_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r suffix3876 = some suffix3909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3909
  | decide +kernel

theorem ok_root_1_4_11_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l suffix3909 = some suffix3942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l ([0, 675, 731, 731, 731, 4230120304824457570, 4131208238839986498, 731, 731, 675, 675, 675, 675, 675, 675, 731, 731, 731, 731, 731, 731, 4472861685538740930, 4346980798373321346, 731, 731, 731, 731, 731, 731, 4571905692792740554, 4446016009534298778, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix3942
  | decide +kernel

theorem ok_root_1_4_11_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r suffix3942 = some suffix3943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r ([3510318420756413122] ++ tail) = some tail from by
      intro tail
      rfl) suffix3943
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
