import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_10.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_8_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2137 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l ([1441837631288119302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_1_8_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2138 = some suffix2139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r ([707073902316065078] ++ tail) = some tail from by
      intro tail
      rfl) suffix2139
  | decide +kernel

theorem ok_root_1_8_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_7.l suffix1864 = some suffix2139 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.r T4_8.l T5_7.l suffix1865 = some suffix2139
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1993)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
            · exact ok_root_1_8_7_b4_b0
            · exact ok_root_1_8_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_1_8_7_b4_b2
            · exact ok_root_1_8_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
            · exact ok_root_1_8_7_b4_b4
            · exact ok_root_1_8_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_1_8_7_b4_b6
            · exact ok_root_1_8_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1994)
            · exact ok_root_1_8_7_b4_b8
            · exact ok_root_1_8_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2028)
            · exact ok_root_1_8_7_b4_b10
            · exact ok_root_1_8_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2062)
            · exact ok_root_1_8_7_b4_b12
            · exact ok_root_1_8_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_1_8_7_b4_b14
            · exact ok_root_1_8_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
            · exact ok_root_1_8_7_b4_b16
            · exact ok_root_1_8_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2130)
            · exact ok_root_1_8_7_b4_b18
            · exact ok_root_1_8_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
            · exact ok_root_1_8_7_b4_b20
            · exact ok_root_1_8_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_1_8_7_b4_b22
            · exact ok_root_1_8_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2134)
            · exact ok_root_1_8_7_b4_b24
            · exact ok_root_1_8_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2136)
            · exact ok_root_1_8_7_b4_b26
            · exact ok_root_1_8_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_1_8_7_b4_b28
            · exact ok_root_1_8_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_1_8_7_b4_b30
            · exact ok_root_1_8_7_b4_b31

theorem ok_root_1_8_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_7.r suffix2139 = some suffix2312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_7.r ([0, 1891641890809426814, 1360093869084284410, 0, 715, 715, 567, 567, 715, 715, 567, 567, 715, 715, 567, 715, 715, 715, 567, 567, 715, 9, 567, 567, 1270023220769656990, 1085375592997171622, 567, 567, 715, 715, 715, 715, 715, 715, 567, 715, 0, 9, 715, 1094443209883637218, 175719017116332902, 567, 21, 715, 715, 715, 715, 715, 715, 9, 2152938630126683142, 9, 139628810680136462, 9, 715, 715, 2044641072674309354, 715, 715, 355792530286933098, 149022891671810918, 4977797281732050, 0, 5321420099752822, 5391659902547042, 567, 567, 5765476323677402, 5791787242935674, 567, 21, 715, 715, 567, 715, 5659983336985842, 5686294273021306, 715, 715, 293164854481514950, 167072817978798758, 567, 567, 5391874634240838, 5774306759685298, 5809413780354370, 715, 715, 715, 715, 14267192631620430, 5312666788606994, 5668796593124546, 5695116119102794, 5685710408898442, 2071662670086485258, 0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 1031331138715850954, 391821395782267978, 0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 5250389737371650, 2260814275602735750, 1855490481013523262, 1387115913382221274, 40778557521130182, 4916473730209154, 2044641475889603858, 1729389338647545578, 463879187296277546, 274727779537049138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2312
  | decide +kernel

theorem ok_root_1_8_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l suffix2313 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l ([0, 187, 187, 187, 187, 187, 567, 187, 187, 31, 187, 187, 187, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187, 31, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_1_8_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r suffix2346 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r ([0, 567, 567, 187, 567, 567, 567, 567, 567, 187, 567, 187, 567, 567, 567, 187, 567, 187, 567, 187, 187, 187, 567, 187, 567, 187, 187, 187, 187, 187, 567, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_1_8_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l suffix2379 = some suffix2412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 782982803039316818, 567, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2412
  | decide +kernel

theorem ok_root_1_8_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r suffix2412 = some suffix2445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r ([0, 187, 567, 567, 567, 567, 567, 567, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 187, 187, 187, 187, 187, 187, 567, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2445
  | decide +kernel

theorem ok_root_1_8_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l suffix2445 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l ([0, 1415, 567, 1415, 567, 6407538995795266, 6398674174842322, 6715221518857906, 6679985640675082, 1415, 1415, 1415, 1415, 6372371744855434, 6354710847665674, 6697637864027890, 6653614482757442, 203985793482387854, 23789031787541086, 187, 187, 6064637757682706, 6389886696961418, 187, 187, 187, 187, 5994372084421534, 6003082244461650, 6363575677048138, 6354719454426562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_1_8_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r suffix2476 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 6337067130353266, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 6011800994444522, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_1_8_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l suffix2509 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l ([0, 1415, 567, 567, 567, 1415, 567, 7664897763777034, 7524117501901330, 6978966501357594, 6917359557539906, 7163529647143202, 187, 187, 187, 6671198171182778, 187, 187, 187, 187, 6688850394551970, 6653623106295546, 6926155684165626] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_1_8_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r suffix2532 = some suffix2565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 567, 567, 567, 567, 567, 567, 187, 187, 187, 187, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2565
  | decide +kernel

theorem ok_root_1_8_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l suffix2565 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_1_8_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r suffix2598 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r ([0, 187, 715, 187, 567, 715, 567, 187, 567, 31, 715, 31, 715, 31, 715, 31, 715, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 31, 187, 31, 715, 31, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_1_8_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l suffix2631 = some suffix2664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 31, 31, 187, 187, 31, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 31, 31, 187, 187, 31, 31, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2664
  | decide +kernel

theorem ok_root_1_8_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r suffix2664 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r ([0, 187, 187, 187, 567, 187, 567, 187, 567, 187, 715, 187, 1071, 187, 715, 187, 1071, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_1_8_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l suffix2697 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l ([0, 31, 31, 31, 1415, 6345992005391826, 6319552203437626, 6680062790743858, 6636048016185202, 31, 31, 31, 31, 31, 31, 31, 6618472959678370, 31, 31, 31, 187, 5941595475956718, 5941526731240586, 6337195929195922, 6310764717176314, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_1_8_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r suffix2730 = some suffix2763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r ([0, 715, 715, 715, 567, 6293112401499802, 715, 6600829326268338, 567, 31, 715, 715, 715, 715, 715, 6574466775062482, 715, 187, 715, 187, 187, 5941466593244442, 715, 6293120999863906, 567, 31, 715, 31, 187, 5879928285058362, 715, 6249166271010434, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix2763
  | decide +kernel

theorem ok_root_1_8_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l suffix2763 = some suffix2796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l ([0, 1415, 187, 7673693739367002, 7541718160448090, 6970178926966866, 6917376670300282, 7242720078010706, 7172334246213978, 31, 1071, 1071, 1071, 6978992132741266, 6917402377189546, 7260329351641490, 7189943528233362, 187, 187, 187, 187, 6671266731333354, 187, 6970178956384258, 187, 31, 31, 187, 187, 6662479161128746, 187, 6978983559641162, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2796
  | decide +kernel

theorem ok_root_1_8_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r suffix2796 = some suffix2829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r ([0, 567, 567, 567, 567, 6864582990993562, 567, 7119549173619050, 567, 1071, 715, 1071, 1071, 6864600112142530, 715, 7128362362624410, 7084373383051682, 187, 187, 187, 187, 187, 567, 187, 567, 187, 187, 187, 187, 187, 6548044178216914, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2829
  | decide +kernel

theorem ok_root_1_8_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l suffix2829 = some suffix2857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2857
  | decide +kernel

theorem ok_root_1_8_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r suffix2857 = some suffix2890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r ([0, 187, 187, 187, 187, 187, 567, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2890
  | decide +kernel

theorem ok_root_1_8_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l suffix2890 = some suffix2914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2914
  | decide +kernel

theorem ok_root_1_8_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r suffix2914 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_1_8_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l suffix2947 = some suffix2948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l ([807617677315412054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2948
  | decide +kernel

theorem ok_root_1_8_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r suffix2948 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r ([0, 567, 567, 187, 567, 5695365403595486, 567, 567, 567, 187, 567, 187, 187, 5603040769856270, 5629334500832206, 187, 567, 187, 536324178970611790, 187, 187, 567, 187, 187, 187, 187, 203427190346347062, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_1_8_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l suffix2977 = some suffix2987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix2987
  | decide +kernel

theorem ok_root_1_8_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r suffix2987 = some suffix3016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r ([0, 187, 187, 187, 187, 567, 567, 567, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 567, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3016
  | decide +kernel

theorem ok_root_1_8_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l suffix3016 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l ([0, 31, 31, 31, 187, 31, 31, 31, 187, 31, 31, 31, 31, 31, 31, 31, 31, 187, 187, 187, 187, 187, 187, 187, 187, 31, 31, 31, 187, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_1_8_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r suffix3049 = some suffix3082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r ([0, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187, 31, 187, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3082
  | decide +kernel

theorem ok_root_1_8_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l suffix3082 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187, 31, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_1_8_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r suffix3115 = some suffix3148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3148
  | decide +kernel

theorem ok_root_1_8_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l suffix3148 = some suffix3172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l ([0, 31, 187, 187, 187, 113627876372247222, 187, 187, 31, 31, 31, 31, 31, 31, 31, 187, 187, 187, 187, 187, 31, 31, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3172
  | decide +kernel

theorem ok_root_1_8_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r suffix3172 = some suffix3205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r ([0, 187, 187, 187, 187, 23529495512216382, 5523832924206054, 187, 187, 31, 187, 187, 187, 41455950262956910, 715, 187, 187, 187, 187, 187, 187, 187, 248357642102108774, 187, 187, 187, 187, 187, 187, 187, 293279297773236870, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3205
  | decide +kernel

theorem ok_root_1_8_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l suffix3205 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_1_8_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r suffix3225 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_1_8_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_7.l suffix2312 = some suffix3258 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.r T4_8.r T5_7.l suffix2313 = some suffix3258
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_1_8_7_b6_b0
            · exact ok_root_1_8_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_1_8_7_b6_b2
            · exact ok_root_1_8_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
            · exact ok_root_1_8_7_b6_b4
            · exact ok_root_1_8_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_1_8_7_b6_b6
            · exact ok_root_1_8_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
            · exact ok_root_1_8_7_b6_b8
            · exact ok_root_1_8_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
            · exact ok_root_1_8_7_b6_b10
            · exact ok_root_1_8_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_1_8_7_b6_b12
            · exact ok_root_1_8_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
            · exact ok_root_1_8_7_b6_b14
            · exact ok_root_1_8_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2857)
            · exact ok_root_1_8_7_b6_b16
            · exact ok_root_1_8_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
            · exact ok_root_1_8_7_b6_b18
            · exact ok_root_1_8_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
            · exact ok_root_1_8_7_b6_b20
            · exact ok_root_1_8_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
            · exact ok_root_1_8_7_b6_b22
            · exact ok_root_1_8_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
            · exact ok_root_1_8_7_b6_b24
            · exact ok_root_1_8_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_1_8_7_b6_b26
            · exact ok_root_1_8_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_1_8_7_b6_b28
            · exact ok_root_1_8_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
            · exact ok_root_1_8_7_b6_b30
            · exact ok_root_1_8_7_b6_b31

theorem ok_root_1_8_7_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l suffix3259 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_1_8_7_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r suffix3292 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r ([0, 567, 5082358725679378, 567, 567, 567, 567, 567, 567, 567, 715, 567, 567, 567, 715, 567, 567, 567, 1243079701441811914, 567, 567, 567, 567, 567, 567, 567, 1603288291995436610, 567, 567, 567, 5065904064583186, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_1_8_7_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l suffix3325 = some suffix3358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3358
  | decide +kernel

theorem ok_root_1_8_7_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r suffix3358 = some suffix3385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3385
  | decide +kernel

theorem ok_root_1_8_7_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l suffix3385 = some suffix3418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3418
  | decide +kernel

theorem ok_root_1_8_7_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r suffix3418 = some suffix3419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r ([6195771706955970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3419
  | decide +kernel

theorem ok_root_1_8_7_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.l suffix3419 = some suffix3451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3451
  | decide +kernel

theorem ok_root_1_8_7_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.r suffix3451 = some suffix3465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3465
  | decide +kernel

theorem ok_root_1_8_7_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.l suffix3465 = some suffix3498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.l ([0, 567, 715, 567, 567, 567, 567, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 567, 567, 567, 567, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix3498
  | decide +kernel

theorem ok_root_1_8_7_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.r suffix3498 = some suffix3530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.r ([0, 715, 715, 567, 715, 715, 715, 567, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 567, 715, 715, 715, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix3530
  | decide +kernel

theorem ok_root_1_8_7_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.l suffix3530 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 715, 715, 715, 715, 567, 567, 567, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 715, 187, 567, 187, 567, 187, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_1_8_7_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.r suffix3563 = some suffix3594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.r ([0, 567, 715, 567, 567, 567, 567, 567, 715, 715, 715, 567, 715, 567, 715, 567, 567, 567, 567, 567, 567, 567, 567, 715, 715, 715, 1052207795360911358, 567, 715, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3594
  | decide +kernel

theorem ok_root_1_8_7_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.l suffix3594 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.l ([0, 567, 567, 567, 567, 715, 715, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715, 567, 567, 567, 567, 715, 715, 567, 567, 715, 715, 715, 567, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_1_8_7_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.r suffix3627 = some suffix3660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.r ([0, 715, 715, 567, 567, 715, 715, 567, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 567, 567, 715, 715, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix3660
  | decide +kernel

theorem ok_root_1_8_7_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.l suffix3660 = some suffix3693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3693
  | decide +kernel

theorem ok_root_1_8_7_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.r suffix3693 = some suffix3725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 715, 567, 567, 567, 715, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3725
  | decide +kernel

theorem ok_root_1_8_7_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l suffix3725 = some suffix3758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 567, 567, 187, 567, 2918682697153061406, 9, 567, 567, 567, 567, 567, 567, 2963586709081809510, 2828399512473887494, 187, 567, 1630311130745532718, 1504210272392589838, 187, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3758
  | decide +kernel

theorem ok_root_1_8_7_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r suffix3758 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r ([0, 567, 9, 567, 567, 567, 9, 567, 567, 2432038653131211842, 2197763528740963546, 567, 1891536294742943258, 567, 508914926249260090, 567, 567, 9, 567, 9, 9, 567, 567, 9, 2630241042970174530, 2422987499181049042, 1378109422629589726, 9, 567, 770123644599260170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_1_8_7_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l suffix3788 = some suffix3821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix3821
  | decide +kernel

theorem ok_root_1_8_7_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r suffix3821 = some suffix3854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 2278968982228895234, 567, 567, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3854
  | decide +kernel

theorem ok_root_1_8_7_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l suffix3854 = some suffix3887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 41403156818555558, 5409466803483494, 567, 567, 446023488004682030, 328912262515388918, 187, 567, 104330406316208846, 5233613696136030, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix3887
  | decide +kernel

theorem ok_root_1_8_7_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r suffix3887 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r ([5628724824676154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
