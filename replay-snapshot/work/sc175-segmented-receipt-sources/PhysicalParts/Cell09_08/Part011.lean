import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_08.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_11_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.r suffix11359 = some suffix11384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1, 363, 363, 363, 363, 363, 1, 1, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11384
  | decide +kernel

theorem ok_root_9_11_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.l suffix11384 = some suffix11415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.l ([0, 363, 363, 363, 363, 13, 363, 363, 363, 363, 363, 363, 363, 2875543969221275106, 363, 3136352525607156918, 363, 13, 363, 363, 363, 363, 363, 3604779663499029986, 363, 3892614215695617206, 363, 13, 363, 13, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11415
  | decide +kernel

theorem ok_root_9_11_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.r suffix11415 = some suffix11448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11448
  | decide +kernel

theorem ok_root_9_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_11.r T5_4.r suffix10549 = some suffix11448 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_9.l T4_11.r T5_4.r suffix10550 = some suffix11448
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10583)
            · exact ok_root_9_11_4_b3_b0
            · exact ok_root_9_11_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10649)
            · exact ok_root_9_11_4_b3_b2
            · exact ok_root_9_11_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10703)
            · exact ok_root_9_11_4_b3_b4
            · exact ok_root_9_11_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
            · exact ok_root_9_11_4_b3_b6
            · exact ok_root_9_11_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10825)
            · exact ok_root_9_11_4_b3_b8
            · exact ok_root_9_11_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10891)
            · exact ok_root_9_11_4_b3_b10
            · exact ok_root_9_11_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10947)
            · exact ok_root_9_11_4_b3_b12
            · exact ok_root_9_11_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11005)
            · exact ok_root_9_11_4_b3_b14
            · exact ok_root_9_11_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11067)
            · exact ok_root_9_11_4_b3_b16
            · exact ok_root_9_11_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11131)
            · exact ok_root_9_11_4_b3_b18
            · exact ok_root_9_11_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11169)
            · exact ok_root_9_11_4_b3_b20
            · exact ok_root_9_11_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
            · exact ok_root_9_11_4_b3_b22
            · exact ok_root_9_11_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11243)
            · exact ok_root_9_11_4_b3_b24
            · exact ok_root_9_11_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11309)
            · exact ok_root_9_11_4_b3_b26
            · exact ok_root_9_11_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11359)
            · exact ok_root_9_11_4_b3_b28
            · exact ok_root_9_11_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11415)
            · exact ok_root_9_11_4_b3_b30
            · exact ok_root_9_11_4_b3_b31

theorem ok_root_9_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_4.l suffix11448 = some suffix11448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11448
  | decide +kernel

theorem ok_root_9_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_4.r suffix11448 = some suffix11449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_11.l T5_4.r ([404352364895186942] ++ tail) = some tail from by
      intro tail
      rfl) suffix11449
  | decide +kernel

theorem ok_root_9_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_4.l suffix11449 = some suffix11450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_4.l ([2281860467158129322] ++ tail) = some tail from by
      intro tail
      rfl) suffix11450
  | decide +kernel

theorem ok_root_9_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_4.r suffix11450 = some suffix11487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_11.r T5_4.r ([0, 621492639958095978, 8748631170329450, 1517594333304239266, 495391833521977538, 8669924699986842, 8177868050476222, 1035279267371415402, 8555644520340338, 8634509133347602, 13, 1462909024124299634, 13, 8247254370340670, 2290586191741820030, 0, 363, 363, 363, 363, 13, 363, 363, 363, 363, 363, 13, 363, 363, 363, 363, 363, 363, 363, 363, 363, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11487
  | decide +kernel

theorem ok_root_9_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_4.l suffix11487 = some suffix11488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_4.l ([3123080371167100754] ++ tail) = some tail from by
      intro tail
      rfl) suffix11488
  | decide +kernel

theorem ok_root_9_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_4.r suffix11488 = some suffix11497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_11.l T5_4.r ([0, 9, 9, 9, 1, 3150212100880322558, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11497
  | decide +kernel

theorem ok_root_9_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_11.r T5_4.l suffix11497 = some suffix11506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_11.r T5_4.l ([0, 9, 3180613334998718274, 9, 2424997608309872514, 3377707116820295574, 4607803493157039262, 1848263464526163966, 3351528809764297554] ++ tail) = some tail from by
      intro tail
      rfl) suffix11506
  | decide +kernel

theorem ok_root_9_11_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix11507 = some suffix11508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.l ([1875101791371799726] ++ tail) = some tail from by
      intro tail
      rfl) suffix11508
  | decide +kernel

theorem ok_root_9_11_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix11508 = some suffix11509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.r ([1087024959724720126] ++ tail) = some tail from by
      intro tail
      rfl) suffix11509
  | decide +kernel

theorem ok_root_9_11_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix11509 = some suffix11532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 9, 363, 363, 363, 363, 363, 363, 363, 363, 363, 9, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11532
  | decide +kernel

theorem ok_root_9_11_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix11532 = some suffix11565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11565
  | decide +kernel

theorem ok_root_9_11_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix11565 = some suffix11566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.l ([1042850168651574510] ++ tail) = some tail from by
      intro tail
      rfl) suffix11566
  | decide +kernel

theorem ok_root_9_11_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix11566 = some suffix11567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.r ([97288070237761534] ++ tail) = some tail from by
      intro tail
      rfl) suffix11567
  | decide +kernel

theorem ok_root_9_11_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix11567 = some suffix11591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.l ([0, 9, 363, 2182006019607721442, 363, 363, 1759168757059360290, 363, 9, 9, 9, 1740644528751523970, 363, 363, 363, 1115338693938821378, 363, 1777139089204483626, 363, 9, 2379417151916529658, 363, 9, 1488355130422229522] ++ tail) = some tail from by
      intro tail
      rfl) suffix11591
  | decide +kernel

theorem ok_root_9_11_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix11591 = some suffix11624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 9, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11624
  | decide +kernel

theorem ok_root_9_11_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix11624 = some suffix11624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11624
  | decide +kernel

theorem ok_root_9_11_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix11624 = some suffix11625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix11625
  | decide +kernel

theorem ok_root_9_11_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix11625 = some suffix11626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix11626
  | decide +kernel

theorem ok_root_9_11_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix11626 = some suffix11627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.r ([2234137099989356246] ++ tail) = some tail from by
      intro tail
      rfl) suffix11627
  | decide +kernel

theorem ok_root_9_11_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix11627 = some suffix11627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11627
  | decide +kernel

theorem ok_root_9_11_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix11627 = some suffix11628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11628
  | decide +kernel

theorem ok_root_9_11_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix11628 = some suffix11629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.l ([1983117736375389114] ++ tail) = some tail from by
      intro tail
      rfl) suffix11629
  | decide +kernel

theorem ok_root_9_11_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix11629 = some suffix11630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.r ([1424706824651238894] ++ tail) = some tail from by
      intro tail
      rfl) suffix11630
  | decide +kernel

theorem ok_root_9_11_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix11630 = some suffix11649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.l ([0, 1147, 1147, 1147, 363, 1, 1, 3730454648892043262, 363, 9, 1, 1147, 1147, 1147, 1, 3973705924650164222, 1147, 1147, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11649
  | decide +kernel

theorem ok_root_9_11_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix11649 = some suffix11674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.l T5_4.r.r ([0, 1147, 1, 363, 363, 1, 363, 363, 363, 1147, 1, 1, 363, 1147, 1147, 363, 363, 1147, 1, 363, 363, 1147, 1147, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11674
  | decide +kernel

theorem ok_root_9_11_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix11674 = some suffix11701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.l ([0, 1147, 363, 3886614429875439522, 363, 4297270309011050462, 363, 363, 363, 1147, 3305650318420347618, 2828339726671703118, 2342047724298972902, 3404729784266615138, 363, 1147, 363, 1147, 363, 1147, 363, 4607855874930208178, 363, 1147, 1147, 2657167088124780542, 3179549237365914870] ++ tail) = some tail from by
      intro tail
      rfl) suffix11701
  | decide +kernel

theorem ok_root_9_11_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix11701 = some suffix11734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11734
  | decide +kernel

theorem ok_root_9_11_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix11734 = some suffix11735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.l ([2794374429942394878] ++ tail) = some tail from by
      intro tail
      rfl) suffix11735
  | decide +kernel

theorem ok_root_9_11_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix11735 = some suffix11752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.l T5_4.r.r ([0, 1, 1, 363, 363, 363, 363, 1, 363, 1, 1, 363, 363, 1, 363, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11752
  | decide +kernel

theorem ok_root_9_11_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix11752 = some suffix11781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.l ([0, 3613219822960361470, 363, 4251982992840064958, 363, 3032712618905620478, 363, 3356483548973080298, 363, 1946671683283274918, 1361151204366733310, 2783848710074755506, 363, 1, 1920269694681700834, 1316743604666584382, 3869999519901638654, 363, 4252312847090925290, 363, 3239935316771856266, 2897824722058792958, 2668118902058753222, 363, 1, 3215578119580322894, 3729786202319548414, 1, 3189780595667144702] ++ tail) = some tail from by
      intro tail
      rfl) suffix11781
  | decide +kernel

theorem ok_root_9_11_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix11781 = some suffix11814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix11814
  | decide +kernel

theorem ok_root_9_11_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix11814 = some suffix11815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.l ([2405405106575454206] ++ tail) = some tail from by
      intro tail
      rfl) suffix11815
  | decide +kernel

theorem ok_root_9_11_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix11815 = some suffix11816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.l T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11816
  | decide +kernel

theorem ok_root_9_11_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix11816 = some suffix11817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.l ([2999405260006141414] ++ tail) = some tail from by
      intro tail
      rfl) suffix11817
  | decide +kernel

theorem ok_root_9_11_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix11817 = some suffix11818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_11.r.r T5_4.r.r ([2630110245548990430] ++ tail) = some tail from by
      intro tail
      rfl) suffix11818
  | decide +kernel

theorem ok_root_9_11_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix11818 = some suffix11819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11819
  | decide +kernel

theorem ok_root_9_11_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix11819 = some suffix11820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.l T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11820
  | decide +kernel

theorem ok_root_9_11_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix11820 = some suffix11821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.l ([2198318576448909310] ++ tail) = some tail from by
      intro tail
      rfl) suffix11821
  | decide +kernel

theorem ok_root_9_11_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix11821 = some suffix11822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_11.r.r T5_4.r.r ([1748433487470784510] ++ tail) = some tail from by
      intro tail
      rfl) suffix11822
  | decide +kernel

theorem ok_root_9_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_11.r T5_4.r suffix11506 = some suffix11822 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.r T3_9.l T4_11.r T5_4.r suffix11507 = some suffix11822
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11630)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
            · exact ok_root_9_11_4_b11_b0
            · exact ok_root_9_11_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
            · exact ok_root_9_11_4_b11_b2
            · exact ok_root_9_11_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11566)
            · exact ok_root_9_11_4_b11_b4
            · exact ok_root_9_11_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11591)
            · exact ok_root_9_11_4_b11_b6
            · exact ok_root_9_11_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11624)
            · exact ok_root_9_11_4_b11_b8
            · exact ok_root_9_11_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11626)
            · exact ok_root_9_11_4_b11_b10
            · exact ok_root_9_11_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11627)
            · exact ok_root_9_11_4_b11_b12
            · exact ok_root_9_11_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11629)
            · exact ok_root_9_11_4_b11_b14
            · exact ok_root_9_11_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11814)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11649)
            · exact ok_root_9_11_4_b11_b16
            · exact ok_root_9_11_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11701)
            · exact ok_root_9_11_4_b11_b18
            · exact ok_root_9_11_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
            · exact ok_root_9_11_4_b11_b20
            · exact ok_root_9_11_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11781)
            · exact ok_root_9_11_4_b11_b22
            · exact ok_root_9_11_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11818)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11815)
            · exact ok_root_9_11_4_b11_b24
            · exact ok_root_9_11_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11817)
            · exact ok_root_9_11_4_b11_b26
            · exact ok_root_9_11_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11819)
            · exact ok_root_9_11_4_b11_b28
            · exact ok_root_9_11_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11821)
            · exact ok_root_9_11_4_b11_b30
            · exact ok_root_9_11_4_b11_b31

theorem ok_root_9_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_4.l suffix11822 = some suffix11822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11822
  | decide +kernel

theorem ok_root_9_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_4.r suffix11822 = some suffix11823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_11.l T5_4.r ([799830646379089918] ++ tail) = some tail from by
      intro tail
      rfl) suffix11823
  | decide +kernel

theorem ok_root_9_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_4.l suffix11823 = some suffix11824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_4.l ([2424990732168199946] ++ tail) = some tail from by
      intro tail
      rfl) suffix11824
  | decide +kernel

theorem ok_root_9_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_4.r suffix11824 = some suffix11866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_11.r T5_4.r ([0, 160918259786513878, 7708023806619190, 971337331086351002, 7751995128774086, 8081290933951630, 1353352286695422962, 709487279721008598, 430843160191782910, 1, 2429520501659766782, 0, 363, 363, 363, 363, 8336026093833390, 363, 1, 363, 363, 363, 1, 1, 1, 363, 363, 363, 13, 363, 1, 1, 1, 363, 1, 1, 8414035442892430, 8045343017455278, 1, 1199763457736945662, 880236634755239934, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11866
  | decide +kernel

theorem ok_root_9_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_4.l suffix11866 = some suffix11867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_4.l ([3475151640994782422] ++ tail) = some tail from by
      intro tail
      rfl) suffix11867
  | decide +kernel

theorem ok_root_9_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_4.r suffix11867 = some suffix11872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_11.l T5_4.r ([0, 13, 1831171306347831110, 2226802347215085566, 1794536536159567870] ++ tail) = some tail from by
      intro tail
      rfl) suffix11872
  | decide +kernel

theorem ok_root_9_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_4.l suffix11872 = some suffix11878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_4.l ([0, 13, 13, 3870017054988622966, 4608163397389109330, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11878
  | decide +kernel

theorem ok_root_9_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_4.r suffix11878 = some suffix11955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_11.r T5_4.r ([0, 2956912230681926370, 2371312904839372310, 3537595107745327202, 3037458527368002694, 13, 13, 2443844920772909826, 2964891068669108054, 2298570250062405398, 4022475947725823286, 0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 13, 1560806000947437566, 2920628346755935074, 0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 13, 13, 363, 1147, 1, 13, 363, 363, 3055402797433363630, 13, 2577819669335383582, 3482532433084030270, 2937799819319582062, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11955
  | decide +kernel

theorem ok_root_9_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_4.l suffix11955 = some suffix11955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11955
  | decide +kernel

theorem ok_root_9_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_4.r suffix11955 = some suffix11955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11955
  | decide +kernel

theorem ok_root_9_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_4.l suffix11955 = some suffix11955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11955
  | decide +kernel

theorem ok_root_9_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_4.r suffix11955 = some suffix11957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_11.r T5_4.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11957
  | decide +kernel

theorem ok_root_9_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_4.l suffix11957 = some suffix11958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_4.l ([3834538534868033534] ++ tail) = some tail from by
      intro tail
      rfl) suffix11958
  | decide +kernel

theorem ok_root_9_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_4.r suffix11958 = some suffix11961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_11.l T5_4.r ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11961
  | decide +kernel

theorem ok_root_9_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_4.l suffix11961 = some suffix11962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_4.l ([4608110648245788434] ++ tail) = some tail from by
      intro tail
      rfl) suffix11962
  | decide +kernel

theorem ok_root_9_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_4.r suffix11962 = some suffix12047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_11.r T5_4.r ([0, 4059327322259890174, 2289000856269430782, 4608053980731965026, 0, 1147, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 3208696426508677118, 1, 3838452294322634750, 0, 363, 363, 363, 363, 1, 363, 363, 363, 1, 363, 363, 363, 1, 1, 1, 363, 1, 1147, 1147, 363, 1, 13, 363, 1, 1, 1, 1, 1, 1, 1, 1, 3143519877991259862, 2864393570104885246, 1, 1, 2522656087124991998, 2987220626900221950, 2838390988467085142, 2541386801499610830, 3297283238887693974, 2892311408068795966, 1, 2937535442641248254, 2505454306463850326, 2909833706124353334, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12047
  | decide +kernel

theorem ok_root_9_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_4.l suffix12047 = some suffix12047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12047
  | decide +kernel

theorem ok_root_9_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_4.r suffix12047 = some suffix12048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_11.l T5_4.r ([1551561512078307326] ++ tail) = some tail from by
      intro tail
      rfl) suffix12048
  | decide +kernel

theorem ok_root_9_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_4.l suffix12048 = some suffix12049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_4.l ([2523933346000867174] ++ tail) = some tail from by
      intro tail
      rfl) suffix12049
  | decide +kernel

theorem ok_root_9_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_4.r suffix12049 = some suffix12060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_11.r T5_4.r ([0, 1, 2843864840821776170, 2321689503235842046, 13, 1, 1, 1, 1, 13, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12060
  | decide +kernel

theorem ok_root_9_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_11.v).add T5_4.v) T1_9 T2_8 T3_9 T4_11 T5_4 suffix10294 = some suffix12060 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_9 T4_11 T5_4 suffix10295 = some suffix12060
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11866)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10301)
            · exact ok_root_9_11_4_b0
            · exact ok_root_9_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
            · exact ok_root_9_11_4_b2
            · exact ok_root_9_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11448)
            · exact ok_root_9_11_4_b4
            · exact ok_root_9_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
            · exact ok_root_9_11_4_b6
            · exact ok_root_9_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11488)
            · exact ok_root_9_11_4_b8
            · exact ok_root_9_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11506)
            · exact ok_root_9_11_4_b10
            · exact ok_root_9_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11822)
            · exact ok_root_9_11_4_b12
            · exact ok_root_9_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11824)
            · exact ok_root_9_11_4_b14
            · exact ok_root_9_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11867)
            · exact ok_root_9_11_4_b16
            · exact ok_root_9_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11878)
            · exact ok_root_9_11_4_b18
            · exact ok_root_9_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_9_11_4_b20
            · exact ok_root_9_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_9_11_4_b22
            · exact ok_root_9_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11958)
            · exact ok_root_9_11_4_b24
            · exact ok_root_9_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11962)
            · exact ok_root_9_11_4_b26
            · exact ok_root_9_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
            · exact ok_root_9_11_4_b28
            · exact ok_root_9_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12049)
            · exact ok_root_9_11_4_b30
            · exact ok_root_9_11_4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
