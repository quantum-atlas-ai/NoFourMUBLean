import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_6_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_4.r suffix2650 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_4.r ([0, 4610688285197893014, 4610191246672755490, 9, 4496670079897385026, 9, 9, 4610802729156197646, 4610288115599776386, 4610543661447903578, 3746200338207481054, 0, 767, 767, 767, 767, 311, 311, 311, 311, 767, 767, 767, 767, 767, 767, 767, 311, 767, 767, 767, 311, 311, 311, 311, 767, 767, 767, 767, 311, 311, 767, 767, 9, 4421810951705008370, 4610855093406244070, 9, 3719239986677214390, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_1_6_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_4.l suffix2699 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_4.l ([0, 9, 9, 1994001539984707062, 2093072193391905926, 674197148357487630, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_1_6_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_4.r suffix2706 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_4.r ([0, 2542908032679907206, 0, 3000031452742692862, 3121377812737424870, 311, 311, 311, 311, 2534775709672976230, 3167051546668039546, 2480025304830086390, 0, 311, 311, 311, 311, 311, 311, 311, 311, 9, 3554493356262251582, 311, 767, 311, 5923356985458134, 9, 664231763374488290, 2696100234804678654, 2570193727983308070, 0, 2183627129241579262, 311, 311, 311, 1097926338173898046, 311, 311, 311, 623, 9, 2183574481532513926, 9, 623, 311, 311, 311, 1119, 311, 311, 311, 623, 623, 1967445877452434950, 623, 1, 623, 9, 311, 0, 311, 623, 311, 311, 311, 623, 311, 311, 623, 623, 623, 623, 899552527600102870, 623, 311, 2513898213421874678, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 623, 623, 623, 311, 311, 0, 311, 311, 311, 311, 311, 311, 311, 9, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 9, 311, 311, 311, 311, 311, 311, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 133378512872815734, 0, 6943678626355818, 311, 311, 7031716782086722, 311, 623, 311, 311, 311, 311, 7427300189707074, 623, 311, 311, 6864685915011282, 628967968749976298, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 2048062070001249870, 0, 2318682315734740702, 2543844339844919254, 1025662139029253502, 623, 623, 623, 623, 623, 623, 623, 623, 2201615268321021582, 623, 1151925570417012094, 2120111228723432614, 0, 9, 2417699926295826094, 9, 767, 9, 1088747821263727822, 9, 9, 623, 623, 9, 767, 1115923307706068150, 623, 311, 311, 9, 2264639257645272694, 9, 767, 9, 1201465243627490558, 9, 133395877425626382, 9, 692053397581380402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_1_6_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_4.l suffix2946 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_4.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_1_6_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_4.r suffix2947 = some suffix3021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_4.r ([0, 9, 3626935001979889922, 9, 9, 9, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 9, 3623034948335875790, 9, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 9, 9, 0, 767, 9, 767, 767, 311, 767, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3021
  | decide +kernel

theorem ok_root_1_6_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_6.v).add T5_4.v) T1_2 T2_0 T3_1 T4_6 T5_4 suffix789 = some suffix3021 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_0 T3_1 T4_6 T5_4 suffix790 = some suffix3021
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
            · exact ok_root_1_6_4_b0
            · exact ok_root_1_6_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_1_6_4_b2
            · exact ok_root_1_6_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_1_6_4_b4
            · exact ok_root_1_6_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_1_6_4_b6
            · exact ok_root_1_6_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix837)
            · exact ok_root_1_6_4_b8
            · exact ok_root_1_6_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
            · exact ok_root_1_6_4_b10
            · exact ok_root_1_6_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
            · exact ok_root_1_6_4_b12
            · exact ok_root_1_6_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_1_6_4_b14
            · exact ok_root_1_6_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_1_6_4_b16
            · exact ok_root_1_6_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
            · exact ok_root_1_6_4_b18
            · exact ok_root_1_6_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
            · exact ok_root_1_6_4_b20
            · exact ok_root_1_6_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2308)
            · exact ok_root_1_6_4_b22
            · exact ok_root_1_6_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
            · exact ok_root_1_6_4_b24
            · exact ok_root_1_6_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
            · exact ok_root_1_6_4_b26
            · exact ok_root_1_6_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
            · exact ok_root_1_6_4_b28
            · exact ok_root_1_6_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_1_6_4_b30
            · exact ok_root_1_6_4_b31

theorem ok_root_1_6_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_5.l suffix3022 = some suffix3023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3023
  | decide +kernel

theorem ok_root_1_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_5.r suffix3023 = some suffix3023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3023
  | decide +kernel

theorem ok_root_1_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_5.l suffix3023 = some suffix3024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3024
  | decide +kernel

theorem ok_root_1_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_5.r suffix3024 = some suffix3024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3024
  | decide +kernel

theorem ok_root_1_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_5.l suffix3024 = some suffix3025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3025
  | decide +kernel

theorem ok_root_1_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_5.r suffix3025 = some suffix3025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3025
  | decide +kernel

theorem ok_root_1_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_5.l suffix3025 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_5.l ([4427045934105482174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_1_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_5.r suffix3026 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_1_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_5.l suffix3026 = some suffix3027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3027
  | decide +kernel

theorem ok_root_1_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_5.r suffix3027 = some suffix3027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3027
  | decide +kernel

theorem ok_root_1_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_5.l suffix3027 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_5.l ([4608977780115772946] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_1_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_5.r suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_1_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_5.l suffix3028 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_5.l ([4589173058991029798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_1_6_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_5.r suffix3029 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_1_6_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_5.l suffix3029 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_5.l ([3852603127856342786] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_1_6_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_5.r suffix3030 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_1_6_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_5.l suffix3030 = some suffix3127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_5.l ([0, 4608110990248273874, 21, 4255907304049420018, 4562152473864397906, 4608686584165910938, 4608863004011890674, 4481086544773109714, 0, 767, 767, 311, 311, 767, 767, 767, 767, 311, 767, 311, 767, 4608326597673449266, 4608494174253077858, 4400084082241308130, 4607390909327753998, 4608836229525305594, 4608405290148472570, 4609003861889161034, 4608572965520753874, 0, 623, 4608084705526637962, 623, 767, 623, 17, 311, 3995138622656095206, 623, 623, 623, 767, 623, 623, 311, 767, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 311, 623, 4256153212687361450, 0, 311, 767, 311, 767, 311, 767, 311, 311, 767, 767, 767, 767, 311, 767, 311, 767, 311, 767, 311, 767, 311, 311, 311, 311, 623, 623, 311, 767, 311, 623, 311, 311, 4508452068534460998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3127
  | decide +kernel

theorem ok_root_1_6_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_5.r suffix3127 = some suffix3127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3127
  | decide +kernel

theorem ok_root_1_6_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_5.l suffix3127 = some suffix3175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_5.l ([0, 21, 21, 0, 767, 311, 767, 311, 767, 21, 21, 4607796027512676518, 4609215453222352258, 21, 21, 0, 767, 767, 767, 311, 767, 311, 767, 767, 767, 767, 311, 767, 311, 767, 311, 767, 767, 311, 311, 311, 767, 767, 767, 767, 767, 311, 311, 311, 767, 4310857287240564742, 4609067087511978182, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3175
  | decide +kernel

theorem ok_root_1_6_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_5.r suffix3175 = some suffix3176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_5.r ([3519108154256850950] ++ tail) = some tail from by
      intro tail
      rfl) suffix3176
  | decide +kernel

theorem ok_root_1_6_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_5.l suffix3176 = some suffix3255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_5.l ([0, 17, 17, 0, 311, 311, 0, 311, 311, 311, 311, 311, 311, 2891317853504873898, 3026426271831229230, 17, 0, 311, 311, 17, 311, 623, 17, 311, 3170540756119528326, 17, 311, 17, 311, 623, 311, 311, 311, 311, 311, 623, 623, 311, 623, 311, 623, 311, 311, 2819260036229580130, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 2936354124774400590, 1022325119742703274, 779166636941767690, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3255
  | decide +kernel

theorem ok_root_1_6_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_5.r suffix3255 = some suffix3255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3255
  | decide +kernel

theorem ok_root_1_6_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_5.l suffix3255 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_5.l ([0, 3296642498330059182, 4607343489342641270, 3450983499546181638, 3242687482984873990, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 2981918255669493766, 4608004484816683510, 2937616749868875782, 1050095175025422926, 1343414090646417646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_1_6_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_5.r suffix3292 = some suffix3293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_5.r ([3216553950479142918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3293
  | decide +kernel

theorem ok_root_1_6_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_5.l suffix3293 = some suffix3466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_5.l ([0, 4185946327132375746, 4609443047381445122, 0, 4483245475441293810, 767, 4473824859957299762, 767, 767, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 4297327412309390726, 4240578860180237138, 3843901453166488702, 4019115252275739014, 4258091882242943594, 4257722446793509066, 4609539916233029994, 4609091359055537914, 0, 623, 623, 623, 767, 623, 623, 623, 623, 623, 623, 767, 623, 623, 623, 767, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 3666673373624055442, 0, 767, 767, 767, 767, 311, 767, 311, 767, 767, 767, 767, 767, 767, 767, 767, 767, 623, 623, 767, 767, 311, 623, 311, 767, 623, 623, 767, 767, 623, 623, 623, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 13, 4303717216027671306, 4285298197860247810, 0, 767, 767, 767, 623, 623, 623, 623, 623, 623, 623, 1435, 623, 1435, 0, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 623, 767, 767, 767, 623, 623, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix3466
  | decide +kernel

theorem ok_root_1_6_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_5.r suffix3466 = some suffix3467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_5.r ([3865095678724142162] ++ tail) = some tail from by
      intro tail
      rfl) suffix3467
  | decide +kernel

theorem ok_root_1_6_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_5.l suffix3467 = some suffix3586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_5.l ([0, 21, 0, 767, 767, 767, 767, 767, 767, 4608406240961860670, 4610051586886583650, 4492319346747115370, 9, 4609777951591765946, 4609311828086146250, 21, 0, 767, 767, 767, 767, 311, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 311, 767, 311, 767, 767, 767, 767, 767, 767, 767, 767, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 4330072334172946438, 4610305278406916634, 4609812689438607170, 4610609301500598418, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 4503060042044770282, 4610218472714887838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3586
  | decide +kernel

theorem ok_root_1_6_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_5.r suffix3586 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_1_6_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_5.l suffix3587 = some suffix3770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_5.l ([0, 0, 3432254057027205710, 0, 311, 311, 767, 311, 311, 767, 767, 0, 0, 623, 623, 311, 3319611281836603530, 623, 311, 2846716196814846190, 623, 623, 3049861290701879690, 2599440218671020922, 623, 623, 311, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 0, 623, 623, 1693361198826058486, 623, 623, 2554347035851487334, 0, 311, 767, 311, 311, 311, 311, 311, 311, 767, 767, 311, 767, 311, 2914740786027296970, 311, 767, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 767, 311, 623, 311, 311, 0, 767, 767, 767, 767, 767, 767, 767, 1639318226636026342, 311, 767, 767, 767, 767, 767, 0, 311, 623, 311, 77027376323621994, 311, 623, 623, 5695167272834690, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 851443781193430014, 0, 2775669169071324250, 623, 623, 623, 623, 623, 623, 623, 623, 1435, 836493388263525838, 2972749595591965602, 0, 767, 767, 767, 767, 2653993591424154422, 767, 767, 767, 767, 623, 623, 767, 767, 623, 623, 311, 767, 767, 767, 767, 767, 953631070709378310, 1435, 767, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 6292411495693250, 0, 7075748828731850, 6469033766942746, 311, 6627423411517402, 311, 7515406939069274, 9, 7137398671858098, 0, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix3770
  | decide +kernel

theorem ok_root_1_6_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_5.r suffix3770 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_1_6_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_5.l suffix3771 = some suffix3900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_5.l ([0, 0, 311, 767, 767, 3472863090221436934, 3245330512099591110, 3514497998102984790, 0, 311, 311, 311, 767, 311, 311, 311, 311, 311, 767, 767, 767, 311, 311, 311, 767, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 767, 311, 311, 311, 311, 0, 767, 767, 767, 767, 767, 311, 311, 767, 767, 767, 767, 767, 767, 3038315197261615150, 4608157089321881978, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1023214185959387550, 862575664283071342, 1325601916402380806, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 311, 767, 311, 767, 767, 767, 767, 767, 767, 767, 767, 767, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 3645710253945882158, 3101426387936071686, 0, 311, 311, 311, 311, 9, 767, 767, 0, 767, 767, 9, 934765165373551142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3900
  | decide +kernel

theorem ok_root_1_6_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_5.r suffix3900 = some suffix3902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_5.r ([0, 3180722352932737030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3902
  | decide +kernel

theorem ok_root_1_6_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_6.v).add T5_5.v) T1_2 T2_0 T3_1 T4_6 T5_5 suffix3021 = some suffix3902 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_0 T3_1 T4_6 T5_5 suffix3022 = some suffix3902
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
            · exact ok_root_1_6_5_b0
            · exact ok_root_1_6_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
            · exact ok_root_1_6_5_b2
            · exact ok_root_1_6_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_1_6_5_b4
            · exact ok_root_1_6_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_1_6_5_b6
            · exact ok_root_1_6_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
            · exact ok_root_1_6_5_b8
            · exact ok_root_1_6_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_1_6_5_b10
            · exact ok_root_1_6_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
            · exact ok_root_1_6_5_b12
            · exact ok_root_1_6_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
            · exact ok_root_1_6_5_b14
            · exact ok_root_1_6_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_1_6_5_b16
            · exact ok_root_1_6_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3175)
            · exact ok_root_1_6_5_b18
            · exact ok_root_1_6_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_1_6_5_b20
            · exact ok_root_1_6_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_1_6_5_b22
            · exact ok_root_1_6_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
            · exact ok_root_1_6_5_b24
            · exact ok_root_1_6_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3586)
            · exact ok_root_1_6_5_b26
            · exact ok_root_1_6_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_1_6_5_b28
            · exact ok_root_1_6_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3900)
            · exact ok_root_1_6_5_b30
            · exact ok_root_1_6_5_b31

theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix3902 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix3903 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix3903 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix3903 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix3903 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix3903 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix781 = some suffix3903 := by
  have h12 : allH [] run_root_1_6 suffix3903 = some suffix3903 := rfl
  have h11 := prepend (f := run_root_1_6) ok_root_1_6_11 h12
  have h10 := prepend (f := run_root_1_6) ok_root_1_6_10 h11
  have h9 := prepend (f := run_root_1_6) ok_root_1_6_9 h10
  have h8 := prepend (f := run_root_1_6) ok_root_1_6_8 h9
  have h7 := prepend (f := run_root_1_6) ok_root_1_6_7 h8
  have h6 := prepend (f := run_root_1_6) ok_root_1_6_6 h7
  have h5 := prepend (f := run_root_1_6) ok_root_1_6_5 h6
  have h4 := prepend (f := run_root_1_6) ok_root_1_6_4 h5
  have h3 := prepend (f := run_root_1_6) ok_root_1_6_3 h4
  have h2 := prepend (f := run_root_1_6) ok_root_1_6_2 h3
  have h1 := prepend (f := run_root_1_6) ok_root_1_6_1 h2
  have h0 := prepend (f := run_root_1_6) ok_root_1_6_0 h1
  exact h0

theorem ok_root_1_7 : run_root_1 T4_7 suffix3903 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([7232761989229670, 7347712191053398, 1552047640823513086, 0, 0, 4591536892328830642, 4609938628638147698, 3708902554447619234, 3583618852344178450, 2903355706933888818, 0, 21, 4250274570699391486, 3808086618215235590, 3424902911483420678, 3998183235290390534, 3200381825879457798, 3245884816283971766, 2957055839378948102, 0, 159852041888444414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix3924 = some suffix3927 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([4096563515151033046, 4608636798907392254, 3814555990308308666] ++ tail) = some tail from by
      intro tail
      rfl) suffix3927
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix3927 = some suffix3930 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([4463708108570978546, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3930
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix3930 = some suffix3933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([3824108880294857902, 3404729096870497462, 2711174665189485290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3933
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix3933 = some suffix3934 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([2657131477831273886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3934
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix49 = some suffix3934 := by
  have h12 : allH [] run_root_1 suffix3934 = some suffix3934 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix3934 = some suffix3973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1459772133102931966, 896224492620435006, 23699889764085758, 5101079400287910, 0, 0, 0, 4802243126844910, 941260068298464162, 0, 5729604956229150, 708221317972307966, 0, 1024194570179087750, 0, 410742355712589142, 698066460709747418, 1767358697050983058, 1334024260015405082, 1087974525287410490, 51390799828212658, 1470745403731269866, 0, 1594282074463942786, 1648326257214870562, 293305194924472770, 970125321682548122, 6608926218947726, 744742420798615550, 2569192321998392390, 0, 0, 0, 0, 2999405061654269414, 2287836415996292174, 2161735772752390962, 2441081999174471678, 1765419108354477454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3973
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix3973 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([5145119097819110, 0, 6195604386614558, 0, 0, 0, 0, 1558251452880162494, 5187361766493998, 518044286447833086, 0, 1874552800061869238, 0, 0, 1342079366282784110, 1855489998252985518, 5240765083839790, 364799097354038846, 0, 1067360874775866806, 1450167408742092494, 5470394420140994, 734094973577051862, 1450167486424812814, 1342573564039622654, 1478016250786844222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_0.v).add T3_4.v).add v.v) T1_2 T2_0 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix3999 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix3999 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix3999 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix3999 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix3999 = some suffix4000 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4000
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix4000 = some suffix4108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 1235974221796310438, 7266550389398534, 423307979241027818, 0, 0, 655687589138791454, 1061152798860639286, 0, 0, 9, 9, 674876024968425470, 0, 5709445165563622, 257440750951882750, 332017333377629342, 548749061230951694, 115599042360113946, 404129012936342242, 6008675347886006, 6237738780179686, 5956538572205518, 7829104703003522, 8414464768170922, 7592327434107378, 7984216616442274, 0, 959756590090276862, 1758081889893879806, 5556797082193782, 963460069007047266, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1596217049319669758, 1895915421931719298, 0, 1161924989184555050, 1787750347074484074, 972598488632129186, 1571533953862981154, 1733883253946397850, 9, 738586916604958626, 1373595266610157282, 504329921280079378, 0, 1075, 1075, 1075, 1075, 419, 419, 1075, 1075, 1075, 1075, 1075, 419, 419, 1075, 1075, 419, 419, 1075, 419, 1075, 1075, 1075, 1075, 1075, 1598775024867005834, 1977042784308237642, 1454660223329948722, 1841961458644251658, 729580554365499026, 0, 9, 1958782335711962778, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 419, 1075, 1075, 1075, 9, 9, 9, 0, 2083630472296090098] ++ tail) = some tail from by
      intro tail
      rfl) suffix4108
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix4108 = some suffix4311 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 221970827191516270, 1390294572516505282, 6924795328526738, 134472643993662746, 0, 0, 511282855934950066, 880569735282948762, 754073645805992306, 1793434203715206106, 860802114249554418, 1513551685476153994, 0, 1228864180568716826, 1724295873178498498, 1490021075222705266, 0, 9, 9, 1642013976348841138, 2092303437197137442, 0, 5692484163534166, 5072634412105406, 5090716098649382, 25299042917415314, 322695479752128794, 7056470050814058, 268336097547778010, 21, 5965806960720958, 5974937960610578, 7425751422482602, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 7276604413310906, 7479369249085162, 7922833103272050, 0, 490898959216263062, 1388281696640839326, 9, 691824630779868978, 5574870187371822, 4942534349278966, 5592780125674386, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1271567283220917818, 16913938163692954, 1115810070894286170, 17537417024108410, 8213859319936658, 6530091433113610, 123404508393896010, 0, 864275170141926730, 1355335178607359154, 782973303403836482, 1116600787259085622, 1607782833747350318, 1994872860001448878, 5, 1886821885245051494, 441051360763311290, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1544732387734770446, 1075, 1075, 1075, 1075, 1075, 1319552122948883482, 1075, 1283523411846075326, 1553739612641825670, 1075, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1166429830208304046, 1075, 386797462863475638, 693473734886945374, 1328559803139281606, 1733884129993667270, 1211466530680533350, 1625797988086968710, 513408141610702154, 459154166435017818, 1391610266297889798, 1292531332219065062, 0, 1949485183215424810, 1787329457459360778, 9, 9, 9, 0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 9, 1436374365304664822, 1958554461927293894, 2102906800917382030, 2003889362155172462, 9, 1193302520843719978, 9, 1017671180577600530, 9, 9, 9, 0, 1026168378571616958, 1751749295544602926, 648103684948881894, 1499697404729536598, 1316291336160122530, 79906921657317762, 1552799212028073778, 1336521194625889810, 0, 1713887032820640090, 1217858158840027330, 9, 2002794463322162690, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4311
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix4311 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 1209959215766868870, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix4314 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix4314 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix4314 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix4314 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix3999 = some suffix4314 := by
  have h12 : allH [] run_root_4 suffix4314 = some suffix4314 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix4314 = some suffix4340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3459827926254766722, 3387181595280345210, 2605116265981716042, 2874387041580861594, 2370419522410439962, 0, 0, 2147590541153338914, 9, 0, 0, 2399370113979684138, 2273195030069416614, 9, 1940407941634151366, 2210298498193884530, 1778278848970428694, 2084224328835126198, 1949036994788119906, 0, 0, 0, 1940021416052650526, 0, 2307192483768956266, 2289036794542421234] ++ tail) = some tail from by
      intro tail
      rfl) suffix4340
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix4340 = some suffix4355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 3458772782678993490, 3378561734354526742, 2839752039904133126, 0, 3333481757002704666, 2874761108485882590, 0, 2840032659860271110, 2929163894834205614, 0, 2630576110558984522, 2657245475249321490] ++ tail) = some tail from by
      intro tail
      rfl) suffix4355
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix4355 = some suffix4403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([285876628227248126, 1114107667746357246, 1786207974935502110, 0, 0, 3697463941293140050, 3387559700783972358, 1, 2363011834973724678, 0, 0, 3054966340883668998, 0, 0, 0, 2333839564561849358, 5, 2398248302881986874, 1649301002546781422, 0, 9, 2810412215217544222, 2784371094851679314, 2215778525548026266, 3455609199130572142, 4166976403281014942, 0, 2225163406690744890, 17, 2110379185019459266, 1189960877374151658, 0, 3377707457377388402, 17, 3055713663100822554, 2531031739865762250, 2082847577068452106, 2640863330326328994, 0, 0, 0, 2368900801200368702, 1954569601374321766, 2404929495794207466, 1279865941722258670, 1963577765768207298, 752592942726189054, 1594281871601676062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4403
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4403 = some suffix4555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([420703898236739582, 1406692651377475582, 5382726100086198, 78896033016057854, 1903178896367426710, 6749767457090354, 1299344722205483334, 0, 21, 3798569818349638334, 3306661552918339590, 0, 0, 1382496667061862406, 945111826094759942, 0, 252198309423646218, 0, 0, 1, 0, 1589766355210474070, 53546223314156114, 3273109972903174150, 0, 0, 1992545915440135318, 0, 2838660537245141938, 3857171937972537370, 0, 4078522487844545286, 0, 2451112478457723842, 1873504095460941374, 2587275482935761958, 1936888268929949694, 9, 1542010803936779226, 9, 1785767730040904690, 0, 4201866334153779346, 4607445843615860258, 3512814977401277078, 17, 4176141511024568858, 4608281179899934562, 4147821871471594946, 4607312789149461086, 3824588409099576898, 4240204886728942310, 2757020660716374642, 3788063844968278010, 9, 3961368231118611738, 2802931266949974738, 4013771591397611762, 3529029946861431018, 0, 9, 0, 3798876505776196298, 4609015369708452002, 3359780181967933438, 4165837581369793702, 9, 9, 3626785318073957566, 4068461084569917954, 9, 3771865082788264586, 2272341551347419570, 0, 9, 9, 3227272773073856122, 9, 0, 9, 0, 4481089752327145322, 4608593397660670586, 3398321228616214706, 0, 0, 2504009029956537726, 1963576800192880110, 0, 17, 2440957992793656614, 17, 2143721228163378486, 2927347769919662906, 17, 2233793314772020982, 3161535173620747318, 1981591259837369942, 17, 1693360883342568798, 2161735176129326174, 0, 1307550317926076414, 0, 2540037064252640854, 3080469535075085486, 2342407273434632190, 3490298263809539566, 1990598433204662174, 2729189111697067406, 2415269361806331902, 3670970031157550902, 2846282830723071702, 2206771361297313118, 1604929635281296518, 0, 1839055891793136330, 2019665726220438266, 3036908286459144650, 1288486594237911038, 2567157337514364294, 707302030912561150, 1594282390852382366, 1866797819997260846, 0, 2128130044334394162, 3082401490364713594, 1451231606552571902, 2657616357898534446, 9, 3001767336262863578, 1577934627683635198, 2712116949911445262, 9, 9, 2326078124864449178, 9, 771188019837104126, 1567824154845974526, 0, 3728989259115485258, 3688456295511735670, 2693160275956632790, 3207020327647013618, 3253283326945516662, 2477489965165641510, 4916858665488014, 0, 1022501443927551998, 0, 1477188758375140678, 1478016250786844222] ++ tail) = some tail from by
      intro tail
      rfl) suffix4555
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
