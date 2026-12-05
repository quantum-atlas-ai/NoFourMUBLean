import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_01.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.l T4_10.l T5_9.l suffix1592 = some suffix1872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_1.r T3_3.l T4_10.l T5_9.l suffix1593 = some suffix1872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
            · exact ok_root_3_10_9_b8_b0
            · exact ok_root_3_10_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_3_10_9_b8_b2
            · exact ok_root_3_10_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_3_10_9_b8_b4
            · exact ok_root_3_10_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_3_10_9_b8_b6
            · exact ok_root_3_10_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_3_10_9_b8_b8
            · exact ok_root_3_10_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_3_10_9_b8_b10
            · exact ok_root_3_10_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
            · exact ok_root_3_10_9_b8_b12
            · exact ok_root_3_10_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_3_10_9_b8_b14
            · exact ok_root_3_10_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
            · exact ok_root_3_10_9_b8_b16
            · exact ok_root_3_10_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_3_10_9_b8_b18
            · exact ok_root_3_10_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
            · exact ok_root_3_10_9_b8_b20
            · exact ok_root_3_10_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1865)
            · exact ok_root_3_10_9_b8_b22
            · exact ok_root_3_10_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
            · exact ok_root_3_10_9_b8_b24
            · exact ok_root_3_10_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
            · exact ok_root_3_10_9_b8_b26
            · exact ok_root_3_10_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
            · exact ok_root_3_10_9_b8_b28
            · exact ok_root_3_10_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1871)
            · exact ok_root_3_10_9_b8_b30
            · exact ok_root_3_10_9_b8_b31

theorem ok_root_3_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.l T4_10.l T5_9.r suffix1872 = some suffix2033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.l T4_10.l T5_9.r ([0, 366023030901079614, 0, 500317810957725694, 824242904551346174, 1013403236946071550, 1351085441341927238, 999, 815156677873168374, 999, 1378107167879663374, 535, 535, 551, 595, 999, 590187416240791526, 551, 595, 50414815460933630, 500476166209007614, 14280611354583038, 473357948860485630, 833285425466101758, 231178924686122566, 194617964282437614, 626462383429140478, 32844619347320494, 248423665592860574, 999, 617323405996175358, 1504207351923126062, 5256154829250078, 0, 999, 851185638016970670, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 1504207974424956382, 1159729687932918450, 1605023101462059858, 0, 535, 535, 535, 535, 535, 535, 551, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 551, 535, 249712292331846846, 447272542038162870, 551, 595, 535, 535, 535, 535, 535, 535, 551, 535, 0, 535, 535, 535, 595, 595, 535, 535, 535, 535, 535, 535, 535, 599906746532978294, 595, 535, 535, 535, 573839524291934890, 1226131394967010242, 0, 999, 999, 551, 595, 327, 999, 327, 595, 327, 327, 327, 327, 327, 327, 327, 327, 999, 266908654768881198, 999, 595, 999, 999, 999, 999, 394416929869134498, 501834706702834710, 551, 595, 999, 999, 999, 595, 1495199688963546606, 59866336942743550, 5493949334109998, 817517688467848382, 1406803144992742598, 322086545538341778, 276654905232456966, 987348255471254974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2033
  | decide +kernel

theorem ok_root_3_10_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l suffix2034 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_3_10_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r suffix2067 = some suffix2100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2100
  | decide +kernel

theorem ok_root_3_10_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l suffix2100 = some suffix2101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l ([1804108713567390530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2101
  | decide +kernel

theorem ok_root_3_10_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r suffix2101 = some suffix2132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r ([0, 551, 551, 3161764044256320902, 2945361727036259670, 551, 551, 3251695393863376166, 2981390549799918846, 551, 551, 551, 551, 551, 551, 551, 551, 551, 1693465493007577086, 551, 1729388874349227974, 2026970857486708734, 2332871773945638566, 551, 551, 551, 2432127282057043966, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2132
  | decide +kernel

theorem ok_root_3_10_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l suffix2132 = some suffix2165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 125509828087903914, 999, 1246581431236273714, 492594399405632582, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 224782267405195242, 551, 71228399951017994, 7249717482003106, 125650453672228730, 7232768899218218, 551, 551, 551, 551, 513161825336948186, 551, 1062592698792850778, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2165
  | decide +kernel

theorem ok_root_3_10_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r suffix2165 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r ([0, 551, 551, 551, 551, 999, 999, 999, 999, 551, 551, 551, 551, 551, 551, 551, 551, 551, 999, 551, 999, 999, 999, 999, 999, 551, 551, 551, 551, 551, 999, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_3_10_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l suffix2198 = some suffix2199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l ([1632655594796296898] ++ tail) = some tail from by
      intro tail
      rfl) suffix2199
  | decide +kernel

theorem ok_root_3_10_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r suffix2199 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r ([0, 551, 2594080655529655662, 3314657896461024454, 3008412181890374838, 2630110306567470422, 2594080707027377454, 3323665095715880006, 3026426606136155262, 551, 551, 551, 551, 551, 551, 3518384429448132954, 3413736727804853234, 1112941666209157118, 1783432190078062406, 2098712084250329086, 2386915046741585462, 1031630822821720062, 1801446700198022878, 2161736168097500950, 2413936713183391190, 551, 551, 551, 2576066741697068670, 551, 999, 2487389967401364314, 2612095590280887758] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_3_10_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l suffix2232 = some suffix2261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2261
  | decide +kernel

theorem ok_root_3_10_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r suffix2261 = some suffix2294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2294
  | decide +kernel

theorem ok_root_3_10_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l suffix2294 = some suffix2295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l ([2363135158529394762] ++ tail) = some tail from by
      intro tail
      rfl) suffix2295
  | decide +kernel

theorem ok_root_3_10_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r suffix2295 = some suffix2324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2324
  | decide +kernel

theorem ok_root_3_10_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l suffix2324 = some suffix2357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2357
  | decide +kernel

theorem ok_root_3_10_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r suffix2357 = some suffix2390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 327, 551, 551, 327, 327, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2390
  | decide +kernel

theorem ok_root_3_10_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l suffix2390 = some suffix2391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l ([2299970642170365802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2391
  | decide +kernel

theorem ok_root_3_10_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r suffix2391 = some suffix2424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2424
  | decide +kernel

theorem ok_root_3_10_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l suffix2424 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l ([7813147225824358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_3_10_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r suffix2425 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r ([6624997174345590] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_3_10_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l suffix2426 = some suffix2427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l ([980345054326230010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2427
  | decide +kernel

theorem ok_root_3_10_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r suffix2427 = some suffix2428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r ([789979692033298430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2428
  | decide +kernel

theorem ok_root_3_10_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l suffix2428 = some suffix2429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l ([7452808328092530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2429
  | decide +kernel

theorem ok_root_3_10_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r suffix2429 = some suffix2430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r ([6229637029396054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2430
  | decide +kernel

theorem ok_root_3_10_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l suffix2430 = some suffix2431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l ([727906255560039346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2431
  | decide +kernel

theorem ok_root_3_10_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r suffix2431 = some suffix2432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r ([528208341775618046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2432
  | decide +kernel

theorem ok_root_3_10_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l suffix2432 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l ([999154743340587386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_3_10_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r suffix2433 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r ([1524685094843330526] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_3_10_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l suffix2434 = some suffix2435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2435
  | decide +kernel

theorem ok_root_3_10_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r suffix2435 = some suffix2447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 115642996493384990, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2447
  | decide +kernel

theorem ok_root_3_10_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l suffix2447 = some suffix2448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l ([746847920329488530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2448
  | decide +kernel

theorem ok_root_3_10_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r suffix2448 = some suffix2481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r ([0, 551, 551, 551, 551, 551, 999, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 260149774169143722, 97434844283272074, 332383525846120866, 106442215034715142, 233066749799430506, 999, 305274113222506834, 999, 584840058574469154, 440227505257839042, 551, 551, 5, 999, 675097176631670642, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix2481
  | decide +kernel

theorem ok_root_3_10_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l suffix2481 = some suffix2482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l ([1615616484576159930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2482
  | decide +kernel

theorem ok_root_3_10_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r suffix2482 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 9, 969711054662430718, 551, 551, 551, 551, 551, 551, 551, 9, 88454462007409878, 9, 395583951852271922, 70281935745711238, 25220108662078982, 551, 551, 9, 9, 575595695071820154, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_3_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.l suffix2033 = some suffix2510 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.l suffix2034 = some suffix2510
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2424)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_3_10_9_b10_b0
            · exact ok_root_3_10_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
            · exact ok_root_3_10_9_b10_b2
            · exact ok_root_3_10_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
            · exact ok_root_3_10_9_b10_b4
            · exact ok_root_3_10_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2199)
            · exact ok_root_3_10_9_b10_b6
            · exact ok_root_3_10_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
            · exact ok_root_3_10_9_b10_b8
            · exact ok_root_3_10_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
            · exact ok_root_3_10_9_b10_b10
            · exact ok_root_3_10_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2357)
            · exact ok_root_3_10_9_b10_b12
            · exact ok_root_3_10_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
            · exact ok_root_3_10_9_b10_b14
            · exact ok_root_3_10_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
            · exact ok_root_3_10_9_b10_b16
            · exact ok_root_3_10_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2427)
            · exact ok_root_3_10_9_b10_b18
            · exact ok_root_3_10_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
            · exact ok_root_3_10_9_b10_b20
            · exact ok_root_3_10_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
            · exact ok_root_3_10_9_b10_b22
            · exact ok_root_3_10_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_3_10_9_b10_b24
            · exact ok_root_3_10_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_3_10_9_b10_b26
            · exact ok_root_3_10_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2448)
            · exact ok_root_3_10_9_b10_b28
            · exact ok_root_3_10_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
            · exact ok_root_3_10_9_b10_b30
            · exact ok_root_3_10_9_b10_b31

theorem ok_root_3_10_9_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l suffix2511 = some suffix2538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l ([0, 1621301831057379118, 1819460291987787382, 2134712703746698822, 1648323540423651046, 1837474776329514574, 2152727170916961806, 2206770306391403950, 551, 595, 551, 595, 551, 595, 551, 595, 1, 959439309141168126, 1, 1522222664907698038, 551, 1094511821733736446, 551, 551, 1103387217040461822, 551, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2538
  | decide +kernel

theorem ok_root_3_10_9_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r suffix2538 = some suffix2539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r ([2107690667812458038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2539
  | decide +kernel

theorem ok_root_3_10_9_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l suffix2539 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l ([0, 2522022675259334038, 2540037116676566374, 17, 2837274984031452374, 551, 595, 3026426434530245886, 551, 595, 3044440841612950702, 2035633511835627150, 1945561407568711558, 551, 2134712635002170918, 2504008422522891782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_3_10_9_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r suffix2555 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r ([2522022503188417958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_3_10_9_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l suffix2556 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l ([0, 999, 999, 999, 17, 999, 999, 999, 999, 551, 595, 551, 595, 999, 999, 999, 999, 999, 1351085621554409270, 1540237183600774958, 17, 999, 999, 999, 999, 999, 999, 551, 999, 999, 999, 999, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_3_10_9_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r suffix2589 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r ([2044640582132845894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_3_10_9_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l suffix2590 = some suffix2619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l ([0, 2558051558093811006, 17, 17, 17, 17, 17, 551, 595, 3053448058030849142, 17, 999, 17, 17, 17, 2062655195440492110, 17, 2449965115430309270, 17, 17, 17, 2044640848378334854, 2161734318615424486, 2540037279646264742, 17, 999, 999, 2567058937506516310, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2619
  | decide +kernel

theorem ok_root_3_10_9_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r suffix2619 = some suffix2620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2620
  | decide +kernel

theorem ok_root_3_10_9_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l suffix2620 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l ([0, 551, 535, 551, 595, 551, 595, 551, 551, 535, 535, 551, 551, 551, 535, 551, 551, 551, 595, 551, 595, 551, 595, 551, 595, 551, 535, 551, 595, 551, 595, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_3_10_9_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r suffix2653 = some suffix2675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r ([0, 595, 595, 595, 595, 595, 535, 535, 595, 535, 595, 595, 595, 595, 595, 595, 535, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2675
  | decide +kernel

theorem ok_root_3_10_9_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l suffix2675 = some suffix2704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l ([0, 551, 595, 551, 551, 595, 551, 595, 551, 595, 551, 551, 551, 551, 595, 551, 595, 2792239167504441222, 551, 595, 551, 595, 551, 595, 551, 551, 551, 551, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2704
  | decide +kernel

theorem ok_root_3_10_9_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r suffix2704 = some suffix2710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2710
  | decide +kernel

theorem ok_root_3_10_9_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l suffix2710 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l ([0, 551, 595, 551, 595, 551, 595, 551, 595, 327, 595, 551, 551, 327, 327, 327, 595, 551, 595, 551, 595, 999, 595, 551, 595, 551, 595, 551, 551, 551, 595, 551, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_3_10_9_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r suffix2743 = some suffix2776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r ([0, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 17, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2776
  | decide +kernel

theorem ok_root_3_10_9_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l suffix2776 = some suffix2809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l ([0, 551, 595, 551, 595, 551, 595, 595, 595, 551, 551, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 2936354748416491262, 595, 551, 551, 551, 595, 551, 595, 551, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2809
  | decide +kernel

theorem ok_root_3_10_9_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r suffix2809 = some suffix2831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix2831
  | decide +kernel

theorem ok_root_3_10_9_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l suffix2831 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l ([780069422121259006] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_3_10_9_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r suffix2832 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_3_10_9_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l suffix2832 = some suffix2833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l ([1459806008340877310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2833
  | decide +kernel

theorem ok_root_3_10_9_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r suffix2833 = some suffix2833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2833
  | decide +kernel

theorem ok_root_3_10_9_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l suffix2833 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l ([572411657594142718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_3_10_9_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r suffix2834 = some suffix2835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r ([1351085638340423446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2835
  | decide +kernel

theorem ok_root_3_10_9_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l suffix2835 = some suffix2836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l ([1324196951581143038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2836
  | decide +kernel

theorem ok_root_3_10_9_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r suffix2836 = some suffix2837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r ([1909532644570418750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2837
  | decide +kernel

theorem ok_root_3_10_9_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l suffix2837 = some suffix2855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l ([0, 303693914969923110, 551, 551, 392732367371263934, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 6482753411243742, 322614361971489746, 331604063269420158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2855
  | decide +kernel

theorem ok_root_3_10_9_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r suffix2855 = some suffix2856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r ([1523074300703100838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2856
  | decide +kernel

theorem ok_root_3_10_9_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l suffix2856 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l ([0, 987485538911768574, 551, 595, 1702903631438548990, 551, 551, 595, 551, 595, 313589810327453102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_3_10_9_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r suffix2867 = some suffix2868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r ([2117084422030397438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2868
  | decide +kernel

theorem ok_root_3_10_9_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l suffix2868 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l ([0, 999, 999, 551, 595, 999, 999, 999, 999, 551, 595, 551, 595, 999, 595, 551, 595, 6606001901845902, 6342230704766638, 320666157436035070, 999, 999, 999, 999, 277464162550938538, 366805882463092006, 286418705271749710, 321426838586654334, 999, 999, 999, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
