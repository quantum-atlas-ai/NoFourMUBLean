import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_11.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_8.r T4_7.r T5_8.r suffix4518 = some suffix5383 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_8.r T4_7.r T5_8.r suffix4519 = some suffix5383
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4855)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4552)
            · exact ok_root_8_7_8_b31_b0
            · exact ok_root_8_7_8_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_8_7_8_b31_b2
            · exact ok_root_8_7_8_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4620)
            · exact ok_root_8_7_8_b31_b4
            · exact ok_root_8_7_8_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4654)
            · exact ok_root_8_7_8_b31_b6
            · exact ok_root_8_7_8_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4720)
            · exact ok_root_8_7_8_b31_b8
            · exact ok_root_8_7_8_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
            · exact ok_root_8_7_8_b31_b10
            · exact ok_root_8_7_8_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4788)
            · exact ok_root_8_7_8_b31_b12
            · exact ok_root_8_7_8_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
            · exact ok_root_8_7_8_b31_b14
            · exact ok_root_8_7_8_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4888)
            · exact ok_root_8_7_8_b31_b16
            · exact ok_root_8_7_8_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
            · exact ok_root_8_7_8_b31_b18
            · exact ok_root_8_7_8_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5020)
            · exact ok_root_8_7_8_b31_b20
            · exact ok_root_8_7_8_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5086)
            · exact ok_root_8_7_8_b31_b22
            · exact ok_root_8_7_8_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
            · exact ok_root_8_7_8_b31_b24
            · exact ok_root_8_7_8_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
            · exact ok_root_8_7_8_b31_b26
            · exact ok_root_8_7_8_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5284)
            · exact ok_root_8_7_8_b31_b28
            · exact ok_root_8_7_8_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_8_7_8_b31_b30
            · exact ok_root_8_7_8_b31_b31

theorem ok_root_8_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_8.v).add T4_7.v).add T5_8.v) T1_4 T2_11 T3_8 T4_7 T5_8 suffix395 = some suffix5383 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_8 T4_7 T5_8 suffix396 = some suffix5383
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
            · exact ok_root_8_7_8_b0
            · exact ok_root_8_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
            · exact ok_root_8_7_8_b2
            · exact ok_root_8_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_8_7_8_b4
            · exact ok_root_8_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_7_8_b6
            · exact ok_root_8_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_8_7_8_b8
            · exact ok_root_8_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_8_7_8_b10
            · exact ok_root_8_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_8_7_8_b12
            · exact ok_root_8_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix883)
            · exact ok_root_8_7_8_b14
            · exact ok_root_8_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
            · exact ok_root_8_7_8_b16
            · exact ok_root_8_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
            · exact ok_root_8_7_8_b18
            · exact ok_root_8_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_8_7_8_b20
            · exact ok_root_8_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
            · exact ok_root_8_7_8_b22
            · exact ok_root_8_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_8_7_8_b24
            · exact ok_root_8_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_8_7_8_b26
            · exact ok_root_8_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_8_7_8_b28
            · exact ok_root_8_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4518)
            · exact ok_root_8_7_8_b30
            · exact ok_root_8_7_8_b31

theorem ok_root_8_7_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_9.l suffix5384 = some suffix5397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_9.l ([0, 3672721658615914502, 3834930040876711942, 3573765796589953030, 3717915872878010374, 3627992701798645766, 3452211913498279942, 3754022976550076486, 3474958678672334854, 3317262640407982086, 3682211793166123014, 3619012190942412806, 2768543898018017870] ++ tail) = some tail from by
      intro tail
      rfl) suffix5397
  | decide +kernel

theorem ok_root_8_7_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_9.r suffix5397 = some suffix5398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_7.l T5_9.r ([1867727215457965370] ++ tail) = some tail from by
      intro tail
      rfl) suffix5398
  | decide +kernel

theorem ok_root_8_7_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_9.l suffix5398 = some suffix5520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_9.l ([0, 5, 5, 3816643332536373254, 2275132522406868978, 5, 5, 3699699503204478982, 5, 5, 1262187992697534026, 1183897056029176914, 1365406248131885006, 5, 0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 2075108302377948298, 0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 1199304220839246078, 0, 915, 915, 915, 915, 915, 915, 915, 915, 5, 5, 5, 0, 915, 915, 915, 511, 915, 915, 511, 915, 511, 915, 511, 915, 915, 915, 915, 915, 511, 915, 511, 915, 511, 915, 511, 915, 511, 511, 511, 511, 2291474598345691710, 0, 915, 915, 915, 915, 915, 915, 915, 511, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 915, 915, 915, 1456423098952709990] ++ tail) = some tail from by
      intro tail
      rfl) suffix5520
  | decide +kernel

theorem ok_root_8_7_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_9.r suffix5520 = some suffix5521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.l T4_7.r T5_9.r ([575559228027041946] ++ tail) = some tail from by
      intro tail
      rfl) suffix5521
  | decide +kernel

theorem ok_root_8_7_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_9.l suffix5521 = some suffix5522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_9.l ([3308272166078604006] ++ tail) = some tail from by
      intro tail
      rfl) suffix5522
  | decide +kernel

theorem ok_root_8_7_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_9.r suffix5522 = some suffix5522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5522
  | decide +kernel

theorem ok_root_8_7_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_9.l suffix5522 = some suffix5640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_9.l ([0, 4032912390976651270, 2761080503133010226, 3092372062157263390, 4599829073432051718, 3879895900078669830, 3987551716000305158, 3389688974040428550, 13, 4257819959569080326, 13, 3906863888903799126, 13, 0, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 915, 915, 915, 915, 1043, 1043, 1043, 1043, 1356762172092205706, 3744875039722488686, 2491079940467624762, 13, 3907013757065117702, 2768482325220037422, 0, 915, 915, 1043, 1043, 1043, 1043, 1043, 1043, 511, 915, 1043, 915, 511, 511, 511, 1043, 511, 915, 915, 915, 511, 915, 1043, 1043, 511, 511, 511, 915, 511, 511, 511, 511, 0, 915, 1043, 1043, 1043, 915, 915, 1043, 1043, 915, 915, 915, 915, 915, 1043, 3988166176531849510, 13, 0, 1043, 1043, 1043, 511, 1043, 1043, 1043, 1043, 1043, 1043, 511, 1043, 1043, 1043, 1043, 1043, 1043, 511, 511, 511, 511, 511, 511, 511, 1043, 0, 1043, 1043, 1043, 1043, 1043] ++ tail) = some tail from by
      intro tail
      rfl) suffix5640
  | decide +kernel

theorem ok_root_8_7_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_9.r suffix5640 = some suffix5641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.l T3_8.r T4_7.r T5_9.r ([1957623285515614354] ++ tail) = some tail from by
      intro tail
      rfl) suffix5641
  | decide +kernel

theorem ok_root_8_7_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_9.l suffix5641 = some suffix5645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_9.l ([0, 3200310074970099718, 3465986912440786950, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5645
  | decide +kernel

theorem ok_root_8_7_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_9.r suffix5645 = some suffix5645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5645
  | decide +kernel

theorem ok_root_8_7_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_9.l suffix5645 = some suffix5667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_9.l ([0, 5, 5, 5, 5, 3389276592729755654, 2534827445077348358, 0, 511, 915, 511, 915, 511, 511, 511, 915, 511, 511, 511, 5, 3281331179385810950, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5667
  | decide +kernel

theorem ok_root_8_7_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_9.r suffix5667 = some suffix5668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.l T4_7.r T5_9.r ([1080147636377351666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5668
  | decide +kernel

theorem ok_root_8_7_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_9.l suffix5668 = some suffix5669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_9.l ([3520135171798949894] ++ tail) = some tail from by
      intro tail
      rfl) suffix5669
  | decide +kernel

theorem ok_root_8_7_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_9.r suffix5669 = some suffix5669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5669
  | decide +kernel

theorem ok_root_8_7_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_9.l suffix5669 = some suffix5757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_9.l ([0, 3762899298508800006, 3834649428328853510, 5, 13, 4041832212925980678, 13, 5, 3790052700288049158, 3888859560830525446, 3690973362549415942, 3020811447592882430, 0, 511, 511, 511, 1043, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 2642694010824552710, 3952234428258639878, 13, 0, 511, 511, 511, 511, 511, 511, 1043, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 3128708722565804550, 3537974412260200454, 3137874586351587334, 3564741408087961606, 2858779329930686470, 3754155595673788422, 13, 3852909765473628166, 3362957681780822022] ++ tail) = some tail from by
      intro tail
      rfl) suffix5757
  | decide +kernel

theorem ok_root_8_7_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_9.r suffix5757 = some suffix5758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_4.l T2_11.r T3_8.r T4_7.r T5_9.r ([2327111968939587082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5758
  | decide +kernel

theorem ok_root_8_7_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_9.l suffix5758 = some suffix5828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_9.l ([0, 9, 537680152557245954, 9, 0, 915, 915, 915, 915, 915, 915, 915, 2552327136252510542, 159813310592578246, 324254842395932330, 2885399994488472270, 0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 3592262825653297510, 511, 915, 915, 915, 915, 9, 915, 915, 915, 915, 915, 9, 511, 915, 1481037772053325354, 9, 244995019145541602, 9, 8730517115676722, 6717921316246946, 9, 0, 9, 915, 915, 9, 915, 915, 855, 855, 915, 9, 855, 915, 915, 9, 855, 855, 915, 855, 855, 915, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5828
  | decide +kernel

theorem ok_root_8_7_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_9.r suffix5828 = some suffix5829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_7.l T5_9.r ([8115124676987338] ++ tail) = some tail from by
      intro tail
      rfl) suffix5829
  | decide +kernel

theorem ok_root_8_7_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.l suffix5830 = some suffix5831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.l ([77372113341642650] ++ tail) = some tail from by
      intro tail
      rfl) suffix5831
  | decide +kernel

theorem ok_root_8_7_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.r suffix5831 = some suffix5832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.r ([8414568916167234] ++ tail) = some tail from by
      intro tail
      rfl) suffix5832
  | decide +kernel

theorem ok_root_8_7_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.l suffix5832 = some suffix5833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.l ([396692919240620390] ++ tail) = some tail from by
      intro tail
      rfl) suffix5833
  | decide +kernel

theorem ok_root_8_7_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.r suffix5833 = some suffix5834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.r ([8028394716404586] ++ tail) = some tail from by
      intro tail
      rfl) suffix5834
  | decide +kernel

theorem ok_root_8_7_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.l suffix5834 = some suffix5859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix5859
  | decide +kernel

theorem ok_root_8_7_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.r suffix5859 = some suffix5860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.r ([224920503866673666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5860
  | decide +kernel

theorem ok_root_8_7_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.l suffix5860 = some suffix5882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix5882
  | decide +kernel

theorem ok_root_8_7_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.r suffix5882 = some suffix5883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.r ([167751242745903838] ++ tail) = some tail from by
      intro tail
      rfl) suffix5883
  | decide +kernel

theorem ok_root_8_7_9_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.l suffix5883 = some suffix5908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix5908
  | decide +kernel

theorem ok_root_8_7_9_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.r suffix5908 = some suffix5909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.r ([8608232833923362] ++ tail) = some tail from by
      intro tail
      rfl) suffix5909
  | decide +kernel

theorem ok_root_8_7_9_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.l suffix5909 = some suffix5924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix5924
  | decide +kernel

theorem ok_root_8_7_9_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.r suffix5924 = some suffix5925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.r ([8186878577916594] ++ tail) = some tail from by
      intro tail
      rfl) suffix5925
  | decide +kernel

theorem ok_root_8_7_9_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.l suffix5925 = some suffix5958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.l ([0, 915, 915, 915, 915, 511, 915, 511, 915, 511, 915, 511, 915, 511, 511, 511, 511, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 915, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix5958
  | decide +kernel

theorem ok_root_8_7_9_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.r suffix5958 = some suffix5959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.r ([288226053639747578] ++ tail) = some tail from by
      intro tail
      rfl) suffix5959
  | decide +kernel

theorem ok_root_8_7_9_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.l suffix5959 = some suffix5992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 511, 511, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix5992
  | decide +kernel

theorem ok_root_8_7_9_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.r suffix5992 = some suffix6012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6012
  | decide +kernel

theorem ok_root_8_7_9_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.l suffix6012 = some suffix6013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.l ([5627308743268754] ++ tail) = some tail from by
      intro tail
      rfl) suffix6013
  | decide +kernel

theorem ok_root_8_7_9_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.r suffix6013 = some suffix6013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6013
  | decide +kernel

theorem ok_root_8_7_9_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.l suffix6013 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.l ([5042879012756262] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_8_7_9_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.r suffix6014 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_8_7_9_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.l suffix6014 = some suffix6025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6025
  | decide +kernel

theorem ok_root_8_7_9_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.r suffix6025 = some suffix6026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6026
  | decide +kernel

theorem ok_root_8_7_9_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.l suffix6026 = some suffix6035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6035
  | decide +kernel

theorem ok_root_8_7_9_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.r suffix6035 = some suffix6036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6036
  | decide +kernel

theorem ok_root_8_7_9_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.l suffix6036 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 855, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_8_7_9_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.r suffix6052 = some suffix6053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6053
  | decide +kernel

theorem ok_root_8_7_9_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.l suffix6053 = some suffix6060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.l ([0, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6060
  | decide +kernel

theorem ok_root_8_7_9_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.r suffix6060 = some suffix6061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6061
  | decide +kernel

theorem ok_root_8_7_9_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.l suffix6061 = some suffix6094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 855, 915, 915, 915, 915, 915, 511, 915, 915, 915, 915, 915, 915, 915, 915, 915, 855, 915, 855, 915, 855, 915, 855, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6094
  | decide +kernel

theorem ok_root_8_7_9_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.r suffix6094 = some suffix6095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_9.l.r ([8326973032385458] ++ tail) = some tail from by
      intro tail
      rfl) suffix6095
  | decide +kernel

theorem ok_root_8_7_9_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.l suffix6095 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_8_7_9_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.r suffix6127 = some suffix6138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_9.l.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6138
  | decide +kernel

theorem ok_root_8_7_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_9.l suffix5829 = some suffix6138 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.l T4_7.r T5_9.l suffix5830 = some suffix6138
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6012)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5831)
            · exact ok_root_8_7_9_b18_b0
            · exact ok_root_8_7_9_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5833)
            · exact ok_root_8_7_9_b18_b2
            · exact ok_root_8_7_9_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5859)
            · exact ok_root_8_7_9_b18_b4
            · exact ok_root_8_7_9_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5882)
            · exact ok_root_8_7_9_b18_b6
            · exact ok_root_8_7_9_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
            · exact ok_root_8_7_9_b18_b8
            · exact ok_root_8_7_9_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5924)
            · exact ok_root_8_7_9_b18_b10
            · exact ok_root_8_7_9_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
            · exact ok_root_8_7_9_b18_b12
            · exact ok_root_8_7_9_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5992)
            · exact ok_root_8_7_9_b18_b14
            · exact ok_root_8_7_9_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
            · exact ok_root_8_7_9_b18_b16
            · exact ok_root_8_7_9_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_8_7_9_b18_b18
            · exact ok_root_8_7_9_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6025)
            · exact ok_root_8_7_9_b18_b20
            · exact ok_root_8_7_9_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6035)
            · exact ok_root_8_7_9_b18_b22
            · exact ok_root_8_7_9_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6052)
            · exact ok_root_8_7_9_b18_b24
            · exact ok_root_8_7_9_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6060)
            · exact ok_root_8_7_9_b18_b26
            · exact ok_root_8_7_9_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6094)
            · exact ok_root_8_7_9_b18_b28
            · exact ok_root_8_7_9_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6127)
            · exact ok_root_8_7_9_b18_b30
            · exact ok_root_8_7_9_b18_b31

theorem ok_root_8_7_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_9.r suffix6138 = some suffix6139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_9.r ([7882830422854482] ++ tail) = some tail from by
      intro tail
      rfl) suffix6139
  | decide +kernel

theorem ok_root_8_7_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_9.l suffix6139 = some suffix6150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_9.l ([0, 9, 9, 3056387246688281502, 2120170687261255210, 3164420861102900410, 9, 9, 1606839495441156258, 702187715581463106, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6150
  | decide +kernel

theorem ok_root_8_7_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_9.r suffix6150 = some suffix6150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6150
  | decide +kernel

theorem ok_root_8_7_9_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.l suffix6151 = some suffix6168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.l ([0, 915, 915, 915, 915, 915, 1043, 1043, 1043, 915, 915, 915, 915, 915, 9, 1043, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6168
  | decide +kernel

theorem ok_root_8_7_9_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.r suffix6168 = some suffix6169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_9.l.r ([1417767475040471298] ++ tail) = some tail from by
      intro tail
      rfl) suffix6169
  | decide +kernel

theorem ok_root_8_7_9_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.l suffix6169 = some suffix6189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.l ([0, 915, 1043, 915, 915, 915, 915, 1043, 915, 1043, 1043, 915, 915, 915, 915, 915, 915, 915, 1043, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix6189
  | decide +kernel

theorem ok_root_8_7_9_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.r suffix6189 = some suffix6190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_9.l.r ([334326310165404894] ++ tail) = some tail from by
      intro tail
      rfl) suffix6190
  | decide +kernel

theorem ok_root_8_7_9_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.l suffix6190 = some suffix6191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.l ([3092020219889362754] ++ tail) = some tail from by
      intro tail
      rfl) suffix6191
  | decide +kernel

theorem ok_root_8_7_9_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.r suffix6191 = some suffix6191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6191
  | decide +kernel

theorem ok_root_8_7_9_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_9.l.l suffix6191 = some suffix6198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_9.l.l ([0, 1043, 1043, 1043, 1043, 1043, 1043] ++ tail) = some tail from by
      intro tail
      rfl) suffix6198
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
