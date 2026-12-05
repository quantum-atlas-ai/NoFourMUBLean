import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_4.r suffix1625 = some suffix2473 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_11.r T5_4.r suffix1626 = some suffix2473
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_8_11_4_b7_b0
            · exact ok_root_8_11_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_8_11_4_b7_b2
            · exact ok_root_8_11_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1789)
            · exact ok_root_8_11_4_b7_b4
            · exact ok_root_8_11_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
            · exact ok_root_8_11_4_b7_b6
            · exact ok_root_8_11_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1911)
            · exact ok_root_8_11_4_b7_b8
            · exact ok_root_8_11_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1913)
            · exact ok_root_8_11_4_b7_b10
            · exact ok_root_8_11_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
            · exact ok_root_8_11_4_b7_b12
            · exact ok_root_8_11_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2013)
            · exact ok_root_8_11_4_b7_b14
            · exact ok_root_8_11_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2077)
            · exact ok_root_8_11_4_b7_b16
            · exact ok_root_8_11_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
            · exact ok_root_8_11_4_b7_b18
            · exact ok_root_8_11_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2197)
            · exact ok_root_8_11_4_b7_b20
            · exact ok_root_8_11_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
            · exact ok_root_8_11_4_b7_b22
            · exact ok_root_8_11_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
            · exact ok_root_8_11_4_b7_b24
            · exact ok_root_8_11_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_8_11_4_b7_b26
            · exact ok_root_8_11_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_8_11_4_b7_b28
            · exact ok_root_8_11_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2440)
            · exact ok_root_8_11_4_b7_b30
            · exact ok_root_8_11_4_b7_b31

theorem ok_root_8_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_4.l suffix2473 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_4.l ([4553146859905543422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_8_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_4.r suffix2474 = some suffix2475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_11.l T5_4.r ([4066758320135331622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2475
  | decide +kernel

theorem ok_root_8_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_4.l suffix2475 = some suffix2475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2475
  | decide +kernel

theorem ok_root_8_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_4.r suffix2475 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_11.r T5_4.r ([3526326000827751550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_8_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_4.l suffix2476 = some suffix2477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_4.l ([3599368334210190702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2477
  | decide +kernel

theorem ok_root_8_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_4.r suffix2477 = some suffix2483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_11.l T5_4.r ([0, 9, 9, 3314657088747626174, 2585715887458500606, 2108738896149291006] ++ tail) = some tail from by
      intro tail
      rfl) suffix2483
  | decide +kernel

theorem ok_root_8_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_4.l suffix2483 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_4.l ([0, 9, 3868600210576988050, 3688455629574949866, 3841577905588996458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_8_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_4.r suffix2488 = some suffix2506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_11.r T5_4.r ([0, 9, 2981391256926588414, 3508312044012915226, 3251606899981011946, 2837584128245992758, 2180173035507945470, 3413736734505388642, 2945362476811177254, 3463275734918626454, 3206570646721273414, 3544340433873267482, 3350685710327315598, 3224585031591526038, 2684452173986947070, 3508311645175942058, 3170541793750605262, 3080469959689600382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2506
  | decide +kernel

theorem ok_root_8_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_4.l suffix2506 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_4.l ([4608067820729777198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_8_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_4.r suffix2507 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_11.l T5_4.r ([0, 21, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_8_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_4.l suffix2510 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_4.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_8_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_4.r suffix2511 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_11.r T5_4.r ([0, 21, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_8_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_4.l suffix2515 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_4.l ([4311528147335814518] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_8_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_4.r suffix2516 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_11.l T5_4.r ([0, 3262023799469513902, 2748772218082172182, 2983397902493162894, 2397948371680632286, 3252467505465138590, 2811418404706065814, 2865610481102495422, 2406481182888828550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_8_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_4.l suffix2525 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_4.l ([0, 21, 4284682472535386082, 4608660471327163698, 21, 4607363850596195446, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_8_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_4.r suffix2532 = some suffix2554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_11.r T5_4.r ([0, 3653428051955424210, 3036686029449862302, 4121292377438558922, 3324560284177144854, 3608975986953034766, 2793939726506138902, 4166991469737138642, 3234905539347487782, 3607794616763423998, 3090303026582265142, 21, 3369139295737617614, 3396538335362031038, 2793421383755898334, 4039893487020153982, 3207326042167450918, 3144991816261049446, 3207760778908147054, 2856656273263304038, 3545139428026490054, 3117561689587850494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2554
  | decide +kernel

theorem ok_root_8_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_4.l suffix2554 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_4.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_8_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_4.r suffix2555 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_11.l T5_4.r ([3553971615001746854] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_8_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_4.l suffix2556 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_8_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_4.r suffix2556 = some suffix2557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_11.r T5_4.r ([3580368879408520590] ++ tail) = some tail from by
      intro tail
      rfl) suffix2557
  | decide +kernel

theorem ok_root_8_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_4.l suffix2557 = some suffix2558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_4.l ([3932114785554759678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2558
  | decide +kernel

theorem ok_root_8_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_4.r suffix2558 = some suffix2559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_11.l T5_4.r ([4248633443065667582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2559
  | decide +kernel

theorem ok_root_8_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_4.l suffix2559 = some suffix2561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_4.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2561
  | decide +kernel

theorem ok_root_8_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_4.r suffix2561 = some suffix2572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_11.r T5_4.r ([0, 21, 3188916386042748374, 3440757428533116262, 3368813865683918678, 2846950522932436678, 3589375958320610574, 3251790816082927150, 3206570419247496734, 2874314807777959406, 3135171854180818334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2572
  | decide +kernel

theorem ok_root_8_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_11.v).add T5_4.v) T1_9 T2_8 T3_8 T4_11 T5_4 suffix785 = some suffix2572 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_8 T4_11 T5_4 suffix786 = some suffix2572
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_8_11_4_b0
            · exact ok_root_8_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
            · exact ok_root_8_11_4_b2
            · exact ok_root_8_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_8_11_4_b4
            · exact ok_root_8_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_8_11_4_b6
            · exact ok_root_8_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_8_11_4_b8
            · exact ok_root_8_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
            · exact ok_root_8_11_4_b10
            · exact ok_root_8_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2477)
            · exact ok_root_8_11_4_b12
            · exact ok_root_8_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_11_4_b14
            · exact ok_root_8_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2554)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_8_11_4_b16
            · exact ok_root_8_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_8_11_4_b18
            · exact ok_root_8_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
            · exact ok_root_8_11_4_b20
            · exact ok_root_8_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_8_11_4_b22
            · exact ok_root_8_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_8_11_4_b24
            · exact ok_root_8_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_8_11_4_b26
            · exact ok_root_8_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2558)
            · exact ok_root_8_11_4_b28
            · exact ok_root_8_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2561)
            · exact ok_root_8_11_4_b30
            · exact ok_root_8_11_4_b31

theorem ok_root_8_11_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_5.l suffix2573 = some suffix2576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_5.l ([0, 2298017650229386806, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2576
  | decide +kernel

theorem ok_root_8_11_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_5.r suffix2576 = some suffix2576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2576
  | decide +kernel

theorem ok_root_8_11_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_5.l suffix2576 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_5.l ([0, 2783909465290710382, 5, 3197774506974256326, 5, 2999537228738207270, 3242599529899637966, 5, 5, 5, 3251843858979364054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_8_11_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_5.r suffix2587 = some suffix2588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_5.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2588
  | decide +kernel

theorem ok_root_8_11_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_5.l suffix2588 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_5.l ([0, 1415927840934764542, 484597150622867454, 439455739023835134, 1730626060003074046, 853294692086693886, 2199430344271207886, 1515437071328616222, 2334107693700095566, 1623022617323642838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_8_11_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_5.r suffix2598 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_8_11_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.l suffix2599 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.l ([0, 495, 1820636231487201094, 495, 2234663932096683654, 1334608136954437630, 1280644024868380670, 495, 1766636986359095142, 2090197475305512958, 1928384290588991414, 2603185646298210094, 2342416372081893110, 1514374250507935742, 1415462021532712958, 2054186296166965246, 1856344314464968686, 495, 5, 495, 5, 495, 5, 495, 2154025264244334102, 2432725459935436398, 2765719170749308374, 5, 2000714104209153854, 1883783172966063878, 2423735818532167286, 2234813255333715566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_8_11_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.r suffix2631 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.r ([1955981470174551622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_8_11_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.l suffix2632 = some suffix2665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.l ([0, 495, 2612667250913582550, 3296642759913577550, 2954641789891386678, 495, 687, 1471, 687, 2990398268359556486, 2720419673735700030, 3233592476497837094, 3035434144642432382, 363, 2351388404144414462, 3098484607868583126, 2792406916234485278, 495, 5, 495, 2981944497757232310, 495, 687, 495, 687, 3080689704140545342, 5, 3350685805285801110, 3062745622902742270, 2819744739773914542, 2558817350480567766, 3188714496843586806, 2864807072879353158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2665
  | decide +kernel

theorem ok_root_8_11_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.r suffix2665 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.r ([2477937240815181166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_8_11_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.l suffix2666 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.l ([0, 363, 754294416751378430, 363, 1172707064296955902, 363, 205426784736124926, 363, 363, 363, 907109254082101246, 363, 1316497135923175422, 363, 385236870189916158, 363, 363, 1308008035016253398, 1289993713824571286, 363, 1731056206312644302, 363, 745576922142154750, 363, 363, 363, 1352736597321195518, 363, 1793790285143088950, 363, 880368620696551422, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_8_11_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.r suffix2699 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.r ([1006346419713376254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_8_11_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.l suffix2700 = some suffix2733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.l ([0, 363, 687, 363, 687, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 687, 363, 687, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2733
  | decide +kernel

theorem ok_root_8_11_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.r suffix2733 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.r ([1838905386233503382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

theorem ok_root_8_11_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.l suffix2734 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.l ([2414350949364539342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_8_11_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.r suffix2735 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.r ([2126656791625342694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_8_11_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.l suffix2736 = some suffix2737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.l ([3017419737308274158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2737
  | decide +kernel

theorem ok_root_8_11_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.r suffix2737 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.r ([2648599342406966798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_8_11_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.l suffix2738 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.l ([0, 363, 1059941636362625022, 363, 1460322336103686142, 363, 1, 363, 363, 9, 363, 1604169500755345406, 363, 363, 363, 1577521101976879102, 1478564978335285246, 363, 1874534351534825390, 363, 1, 363, 363, 1730349111955554302, 363, 1973297192974229502, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_8_11_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.r suffix2767 = some suffix2768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.r ([1244597768547483646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2768
  | decide +kernel

theorem ok_root_8_11_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.l suffix2768 = some suffix2801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 2071981092587855870, 363, 2576067497233391318, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 2396283740138512238, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2801
  | decide +kernel

theorem ok_root_8_11_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.r suffix2801 = some suffix2802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.r ([1973446520648769430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2802
  | decide +kernel

theorem ok_root_8_11_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.l suffix2802 = some suffix2803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.l ([2577354549782125886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2803
  | decide +kernel

theorem ok_root_8_11_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.r suffix2803 = some suffix2804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2804
  | decide +kernel

theorem ok_root_8_11_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.l suffix2804 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.l ([2946258387672767654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_8_11_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.r suffix2805 = some suffix2806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2806
  | decide +kernel

theorem ok_root_8_11_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.l suffix2806 = some suffix2838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.l ([0, 1848351686070902374, 5, 495, 2064313516562587102, 1335416042763067190, 1299317100245950246, 363, 1677373178399170166, 1147, 5, 363, 2118110687627583014, 363, 1344080752454672246, 363, 363, 5, 5, 495, 5, 1776627914289192502, 2100675981286055326, 5, 1147, 5, 1147, 5, 1147, 5, 363, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2838
  | decide +kernel

theorem ok_root_8_11_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.r suffix2838 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_5.l.r ([1875364676632583670] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_8_11_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.l suffix2839 = some suffix2872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.l ([0, 363, 2370338406136814934, 363, 687, 363, 363, 363, 363, 363, 2424126781117177246, 363, 2703125683474799894, 363, 363, 363, 363, 495, 5, 495, 5, 363, 2253587502818401606, 363, 2523601187559709886, 1147, 5, 2946337380837104774, 5, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2872
  | decide +kernel

theorem ok_root_8_11_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.r suffix2872 = some suffix2873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_5.l.r ([2316339251152690510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2873
  | decide +kernel

theorem ok_root_8_11_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.l suffix2873 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.l ([2703011488653647302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_8_11_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.r suffix2874 = some suffix2875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2875
  | decide +kernel

theorem ok_root_8_11_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.l suffix2875 = some suffix2876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.l ([3062886128496418118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2876
  | decide +kernel

theorem ok_root_8_11_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.r suffix2876 = some suffix2877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2877
  | decide +kernel

theorem ok_root_8_11_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.l suffix2877 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.l ([0, 1147, 1, 363, 2189904656421887606, 363, 1, 363, 363, 1147, 1147, 2270692638912945870, 1147, 363, 363, 1147, 1147, 5, 1147, 363, 2055165751488159310, 1147, 1147, 363, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_8_11_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.r suffix2902 = some suffix2903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_5.l.r ([1974074767350701678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2903
  | decide +kernel

theorem ok_root_8_11_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.l suffix2903 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.l ([0, 363, 2486917940121705966, 363, 363, 363, 363, 363, 363, 363, 2567701515984707142, 363, 2855703202391662014, 363, 363, 363, 363, 1147, 5, 363, 2811132918276037894, 363, 363, 363, 363, 1147, 5, 1147, 2882953223855938886, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_8_11_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.r suffix2936 = some suffix2937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_5.l.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_5.l.r ([2415027343069289934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2937
  | decide +kernel

theorem ok_root_8_11_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_5.l suffix2598 = some suffix2937 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_11.r T5_5.l suffix2599 = some suffix2937
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2734)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_8_11_5_b6_b0
            · exact ok_root_8_11_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
            · exact ok_root_8_11_5_b6_b2
            · exact ok_root_8_11_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
            · exact ok_root_8_11_5_b6_b4
            · exact ok_root_8_11_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2733)
            · exact ok_root_8_11_5_b6_b6
            · exact ok_root_8_11_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
            · exact ok_root_8_11_5_b6_b8
            · exact ok_root_8_11_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_8_11_5_b6_b10
            · exact ok_root_8_11_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_8_11_5_b6_b12
            · exact ok_root_8_11_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_8_11_5_b6_b14
            · exact ok_root_8_11_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
            · exact ok_root_8_11_5_b6_b16
            · exact ok_root_8_11_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_8_11_5_b6_b18
            · exact ok_root_8_11_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_8_11_5_b6_b20
            · exact ok_root_8_11_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_8_11_5_b6_b22
            · exact ok_root_8_11_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
            · exact ok_root_8_11_5_b6_b24
            · exact ok_root_8_11_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
            · exact ok_root_8_11_5_b6_b26
            · exact ok_root_8_11_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
            · exact ok_root_8_11_5_b6_b28
            · exact ok_root_8_11_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_8_11_5_b6_b30
            · exact ok_root_8_11_5_b6_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
