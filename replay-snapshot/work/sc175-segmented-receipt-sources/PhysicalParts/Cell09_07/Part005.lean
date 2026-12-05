import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_07.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.r suffix4162 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.l T5_5.l.r ([1651229614648909166] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_9_0_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.l suffix4163 = some suffix4164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.l ([3020191324227995434] ++ tail) = some tail from by
      intro tail
      rfl) suffix4164
  | decide +kernel

theorem ok_root_9_0_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.r suffix4164 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_9.l.r T2_7.r.r T3_9.l.r T4_0.l.r T5_5.l.r ([2470374702284266282] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_9_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_5.l suffix3819 = some suffix4165 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_7.r T3_9.l T4_0.l T5_5.l suffix3820 = some suffix4165
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4150)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
            · exact ok_root_9_0_5_b8_b0
            · exact ok_root_9_0_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
            · exact ok_root_9_0_5_b8_b2
            · exact ok_root_9_0_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
            · exact ok_root_9_0_5_b8_b4
            · exact ok_root_9_0_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_9_0_5_b8_b6
            · exact ok_root_9_0_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_9_0_5_b8_b8
            · exact ok_root_9_0_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_9_0_5_b8_b10
            · exact ok_root_9_0_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_9_0_5_b8_b12
            · exact ok_root_9_0_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_9_0_5_b8_b14
            · exact ok_root_9_0_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
            · exact ok_root_9_0_5_b8_b16
            · exact ok_root_9_0_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
            · exact ok_root_9_0_5_b8_b18
            · exact ok_root_9_0_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4155)
            · exact ok_root_9_0_5_b8_b20
            · exact ok_root_9_0_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
            · exact ok_root_9_0_5_b8_b22
            · exact ok_root_9_0_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_9_0_5_b8_b24
            · exact ok_root_9_0_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
            · exact ok_root_9_0_5_b8_b26
            · exact ok_root_9_0_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4162)
            · exact ok_root_9_0_5_b8_b28
            · exact ok_root_9_0_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_9_0_5_b8_b30
            · exact ok_root_9_0_5_b8_b31

theorem ok_root_9_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_5.r suffix4165 = some suffix4181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.l T4_0.l T5_5.r ([0, 1569612019806510382, 2181696948975705090, 1659911989780028566, 1596308539876318630, 1542239162143350142, 2235379873872878710, 2046308034606537910, 583798527310700350, 1614524647724817726, 1506324362431569262, 2424926349958323170, 2055631463772069094, 2469646004584979502, 1479733137704492494, 2091853242639064222] ++ tail) = some tail from by
      intro tail
      rfl) suffix4181
  | decide +kernel

theorem ok_root_9_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_5.l suffix4181 = some suffix4296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_5.l ([0, 3906644742826738454, 3271250884532983858, 9, 3484114862389207742, 9, 9, 4293044529332978502, 0, 279, 3270613889024268874, 9, 9, 279, 279, 279, 9, 279, 743, 279, 3706777430019545522, 279, 279, 279, 279, 9, 9, 9, 9, 279, 9, 9, 9, 3734150382071322994, 3243513280873896642, 4211083462263707706, 9, 279, 279, 279, 9, 4607918623327560038, 4004146500514256602, 0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 4275737567671992326, 3644838409933895066, 9, 9, 9, 3942040603399566890, 3360874585447733786, 9, 3636762432603841738, 3091449401605306650, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4296
  | decide +kernel

theorem ok_root_9_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_5.r suffix4296 = some suffix4313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.l T4_0.r T5_5.r ([0, 9, 9, 2775380863716694874, 2460322549666421762, 3288320742130719258, 9, 2433660802046106482, 2109437233776827470, 9, 9, 2838615778817743730, 5, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4313
  | decide +kernel

theorem ok_root_9_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_5.l suffix4313 = some suffix4326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_5.l ([0, 2399314699496932818, 1786860335074265362, 1291992140777654330, 8721445942594846, 2210269068171543994, 1354629120156551722, 1904165030768223850, 1161176645774575994, 1921994711638018258, 1143021510278913166, 2507203178569549554, 1993775229474626162] ++ tail) = some tail from by
      intro tail
      rfl) suffix4326
  | decide +kernel

theorem ok_root_9_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_5.r suffix4326 = some suffix4329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.r T4_0.l T5_5.r ([0, 710241398657719790, 1507105716379491638] ++ tail) = some tail from by
      intro tail
      rfl) suffix4329
  | decide +kernel

theorem ok_root_9_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_5.l suffix4329 = some suffix4342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_5.l ([0, 9, 9, 2993503977479775038, 2479865076771014474, 3736210888246976590, 9, 2525384702595515514, 2038960758911321938, 9, 3047388843408868610, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4342
  | decide +kernel

theorem ok_root_9_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_5.r suffix4342 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.l T2_7.r T3_9.r T4_0.r T5_5.r ([0, 1912042895268354834, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_5.l suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_5.r suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_5.l suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_5.r suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_5.l suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_5.r suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.r T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_5.l suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_5.r suffix4350 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.l T3_9.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_9_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_5.l suffix4350 = some suffix4351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_5.l ([2965708581837601786] ++ tail) = some tail from by
      intro tail
      rfl) suffix4351
  | decide +kernel

theorem ok_root_9_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_5.r suffix4351 = some suffix4352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.l T4_0.l T5_5.r ([2307938312611961966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4352
  | decide +kernel

theorem ok_root_9_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_5.l suffix4352 = some suffix4353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_5.l ([3465098353627928826] ++ tail) = some tail from by
      intro tail
      rfl) suffix4353
  | decide +kernel

theorem ok_root_9_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_5.r suffix4353 = some suffix4354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.l T4_0.r T5_5.r ([2757814533358623698] ++ tail) = some tail from by
      intro tail
      rfl) suffix4354
  | decide +kernel

theorem ok_root_9_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_5.l suffix4354 = some suffix4355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_5.l ([2380759341257607698] ++ tail) = some tail from by
      intro tail
      rfl) suffix4355
  | decide +kernel

theorem ok_root_9_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_5.r suffix4355 = some suffix4355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.r T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4355
  | decide +kernel

theorem ok_root_9_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_5.l suffix4355 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_5.l ([2875979378584201170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_9_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_5.r suffix4356 = some suffix4357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_7.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_9.r T2_7.r T3_9.r T4_0.r T5_5.r ([2389256874735655874] ++ tail) = some tail from by
      intro tail
      rfl) suffix4357
  | decide +kernel

theorem ok_root_9_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add T4_0.v).add T5_5.v) T1_9 T2_7 T3_9 T4_0 T5_5 suffix3809 = some suffix4357 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_7 T3_9 T4_0 T5_5 suffix3810 = some suffix4357
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
            · exact ok_root_9_0_5_b0
            · exact ok_root_9_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_9_0_5_b2
            · exact ok_root_9_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
            · exact ok_root_9_0_5_b4
            · exact ok_root_9_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
            · exact ok_root_9_0_5_b6
            · exact ok_root_9_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_9_0_5_b8
            · exact ok_root_9_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4296)
            · exact ok_root_9_0_5_b10
            · exact ok_root_9_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_9_0_5_b12
            · exact ok_root_9_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
            · exact ok_root_9_0_5_b14
            · exact ok_root_9_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b16
            · exact ok_root_9_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b18
            · exact ok_root_9_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b20
            · exact ok_root_9_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_0_5_b22
            · exact ok_root_9_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4351)
            · exact ok_root_9_0_5_b24
            · exact ok_root_9_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4353)
            · exact ok_root_9_0_5_b26
            · exact ok_root_9_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
            · exact ok_root_9_0_5_b28
            · exact ok_root_9_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4356)
            · exact ok_root_9_0_5_b30
            · exact ok_root_9_0_5_b31

theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix4357 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_6 ([0, 1362183309953604742, 2019172156612549634, 1123465386231331990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix4361 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix4361 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix4361 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix4361 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix4361 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_9_0 : run_root_9 T4_0 suffix3657 = some suffix4361 := by
  have h12 : allH [] run_root_9_0 suffix4361 = some suffix4361 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

theorem ok_root_9_1 : run_root_9 T4_1 suffix4361 = some suffix4371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 0, 3788571457590280694, 3135206962208618634, 3370874441967092158, 9, 0, 2595030333871102794, 9, 1361796668516736022] ++ tail) = some tail from by
      intro tail
      rfl) suffix4371
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix4371 = some suffix4373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([3959941236815786654, 2828267759888737730] ++ tail) = some tail from by
      intro tail
      rfl) suffix4373
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix4373 = some suffix4373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4373
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix4373 = some suffix4373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4373
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix4373 = some suffix4373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4373
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix4373 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([2713132598099451542, 2966582431597026814] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix4375 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix4375 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix4375 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix4375 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_7.v).add T3_9.v).add T4_11.v).add v.v) T1_9 T2_7 T3_9 T4_11 v

theorem ok_root_9_11_0 : run_root_9_11 T5_0 suffix4377 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix4377 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix4377 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix4377 = some suffix4379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_3 ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4379
  | decide +kernel

theorem ok_root_9_11_4 : run_root_9_11 T5_4 suffix4379 = some suffix4594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_4 ([0, 3137883047445127894, 0, 13, 1877398519617480434, 2885914564961919630, 2426600179791906106, 0, 2373093544643220174, 0, 1832582425141470698, 702557202453653994, 1247492833895651114, 45032317728762950, 13, 1161255810585619726, 0, 13, 3210112388467961862, 13, 2976320868293971974, 13, 3218922078996074502, 13, 13, 13, 13, 0, 2390826468905079758, 1526381631347468170, 2922040118861762990, 2327626541034800426, 13, 2021434542755792362, 0, 363, 363, 363, 363, 13, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 13, 363, 363, 363, 13, 363, 363, 363, 363, 363, 363, 363, 363, 363, 0, 363, 363, 363, 363, 363, 216169069351963210, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 468369988086344666, 363, 363, 13, 477377247206820586, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 0, 363, 363, 363, 363, 363, 363, 2939993399542493190, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 3309024532004843526, 363, 13, 363, 13, 363, 363, 363, 363, 363, 363, 363, 363, 363, 0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1724583994755183954, 603478087625845098, 2435880057163944614, 1598404040753792602, 13, 2156225872684288162, 13, 2651423919694415602, 2633484287577646690, 1922012303966030506, 3146705529194595338, 0, 363, 2228155923934783810, 3011588744749622546, 2732277607324280802, 13, 1985203436254693530, 13, 2408321898969122666, 363, 363, 363, 363, 363, 363, 363, 363, 13, 2453089614908021242, 13, 2858193679129753818, 13, 13, 13, 363, 363, 363, 363, 363, 363, 363, 363, 13, 13, 2210216291512362946, 13, 1270010725160888446, 2614964113651542866, 13, 2678652225556035714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4594
  | decide +kernel

theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix4594 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_5 ([0, 1017413302064347866, 8423279921463150, 0, 153118186069470478, 8212556422807310, 0, 687, 687, 687, 687, 1184116856074471722, 1724249744321964034, 687, 687, 687, 687, 687, 774561968804514274, 687, 687, 687, 687, 687, 687, 687, 2003200242561402994, 687, 687, 687, 687, 1346026540652521994, 687, 1868162622559840474, 687, 656400809310822062, 1107441313317259682, 8607457602240038, 0, 8573075085454582, 8204051587239438, 687, 687, 8678482097654830, 8950770332257274, 8458751805173094, 363, 7940598016462462, 363, 687, 363, 8116322216512894, 363, 8177766135967174, 8739484578102974, 8273922923872198, 198039644733325046, 687, 225175634137271550, 8607672048508646, 363, 88961033649455102, 363, 404023788725018622, 8493738818285038, 363, 8247637476835166, 7830570155933598, 0, 363, 687, 687, 687, 369291122228226802, 687, 1044654801240844610, 687, 363, 363, 363, 363, 363, 363, 363, 363, 687, 687, 687, 687, 954398091125173090, 687, 1652060209307453882, 687, 363, 363, 363, 363, 363, 363, 363, 363, 592867393429053350, 8581583474658486, 162125273349565442, 8159710906629758, 1363785852958276846, 2092986362680089370, 1669200461871193422, 1079729789830438710, 1061215057251147494, 1966437487815433526, 1686810793867222462, 530945377026604606, 1435729097552579546, 710491872425942910, 358706996339285630, 251440724751543502, 2317682704826506790] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix4712 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix4712 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix4712 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix4712 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix4712 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix4712 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix4377 = some suffix4712 := by
  have h12 : allH [] run_root_9_11 suffix4712 = some suffix4712 := rfl
  have h11 := prepend (f := run_root_9_11) ok_root_9_11_11 h12
  have h10 := prepend (f := run_root_9_11) ok_root_9_11_10 h11
  have h9 := prepend (f := run_root_9_11) ok_root_9_11_9 h10
  have h8 := prepend (f := run_root_9_11) ok_root_9_11_8 h9
  have h7 := prepend (f := run_root_9_11) ok_root_9_11_7 h8
  have h6 := prepend (f := run_root_9_11) ok_root_9_11_6 h7
  have h5 := prepend (f := run_root_9_11) ok_root_9_11_5 h6
  have h4 := prepend (f := run_root_9_11) ok_root_9_11_4 h5
  have h3 := prepend (f := run_root_9_11) ok_root_9_11_3 h4
  have h2 := prepend (f := run_root_9_11) ok_root_9_11_2 h3
  have h1 := prepend (f := run_root_9_11) ok_root_9_11_1 h2
  have h0 := prepend (f := run_root_9_11) ok_root_9_11_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix3657 = some suffix4712 := by
  have h12 : allH [] run_root_9 suffix4712 = some suffix4712 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix4712 = some suffix4733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 2119700096469190370, 1070273560596777514, 0, 2876040950867526698, 0, 9, 0, 6643931271727618, 2847904023798636550, 9, 9, 3236303358365014098, 3137312749609031810, 5, 2822492941791009714, 2344663433707789138, 0, 2841048324310867462, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4733
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4733 = some suffix4744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7188035177998378, 196356872454187514, 2866586590149352106, 5, 9, 9, 21, 9, 3263457751493252954, 2507372754970352562, 2201119527972903666] ++ tail) = some tail from by
      intro tail
      rfl) suffix4744
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_7.v) T1_9 T2_7 L3 L4 L5 suffix0 = some suffix4744 := by
  have h12 : allH [] run_root suffix4744 = some suffix4744 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_07
