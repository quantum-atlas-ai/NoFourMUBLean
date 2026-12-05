import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_07.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_9_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_3.l suffix7397 = some suffix7699 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.r T3_10.l T4_9.r T5_3.l suffix7398 = some suffix7699
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7417)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7399)
            · exact ok_root_10_9_3_b10_b0
            · exact ok_root_10_9_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
            · exact ok_root_10_9_3_b10_b2
            · exact ok_root_10_9_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
            · exact ok_root_10_9_3_b10_b4
            · exact ok_root_10_9_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7413)
            · exact ok_root_10_9_3_b10_b6
            · exact ok_root_10_9_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
            · exact ok_root_10_9_3_b10_b8
            · exact ok_root_10_9_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_10_9_3_b10_b10
            · exact ok_root_10_9_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_10_9_3_b10_b12
            · exact ok_root_10_9_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7416)
            · exact ok_root_10_9_3_b10_b14
            · exact ok_root_10_9_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7630)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
            · exact ok_root_10_9_3_b10_b16
            · exact ok_root_10_9_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7497)
            · exact ok_root_10_9_3_b10_b18
            · exact ok_root_10_9_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7551)
            · exact ok_root_10_9_3_b10_b20
            · exact ok_root_10_9_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
            · exact ok_root_10_9_3_b10_b22
            · exact ok_root_10_9_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7631)
            · exact ok_root_10_9_3_b10_b24
            · exact ok_root_10_9_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
            · exact ok_root_10_9_3_b10_b26
            · exact ok_root_10_9_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7654)
            · exact ok_root_10_9_3_b10_b28
            · exact ok_root_10_9_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7680)
            · exact ok_root_10_9_3_b10_b30
            · exact ok_root_10_9_3_b10_b31

theorem ok_root_10_9_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_3.r suffix7699 = some suffix7706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_3.r ([0, 3461728803815720338, 3317464082225514162, 3346170141343708158, 2922066507541661450, 3465748618184034482, 3128700141284892126] ++ tail) = some tail from by
      intro tail
      rfl) suffix7706
  | decide +kernel

theorem ok_root_10_9_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_3.l suffix7706 = some suffix7715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_3.l ([0, 0, 559, 559, 527, 527, 559, 527, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7715
  | decide +kernel

theorem ok_root_10_9_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_3.r suffix7715 = some suffix7715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7715
  | decide +kernel

theorem ok_root_10_9_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_3.l suffix7715 = some suffix7844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_3.l ([0, 1678411682730221230, 1291004920102739966, 5, 1785697551945998334, 0, 559, 559, 559, 3129774564452604702, 559, 559, 559, 3475795545807658666, 527, 559, 527, 527, 527, 527, 559, 559, 559, 559, 527, 527, 527, 527, 559, 559, 559, 559, 0, 5, 527, 527, 527, 5, 527, 527, 527, 0, 1479, 2751458632586501258, 1479, 1479, 559, 5, 1479, 421732689947663178, 1479, 3147168675199458770, 1479, 2786801153977884530, 655163792262520478, 5, 1479, 5, 559, 527, 1479, 319, 559, 559, 1479, 1479, 527, 527, 1479, 527, 559, 610444387071040654, 1479, 1479, 0, 5, 674685420822337730, 5, 5, 527, 527, 2372944948317133622, 5, 5, 449018102093453658, 5, 527, 527, 527, 527, 5, 5, 5, 970995827650599966, 628695747658784006, 5, 3794922778432380418, 5, 0, 1613717324262383614, 5, 1541686015541772286, 1208727730078965758, 1, 527, 527, 1479, 527, 933982348595511078, 5, 1479, 691122220705046070, 527, 527, 1, 527, 5, 0, 5, 527, 527, 527, 527, 5, 527, 527, 5, 970582385374535222, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7844
  | decide +kernel

theorem ok_root_10_9_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_3.r suffix7844 = some suffix7847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_3.r ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7847
  | decide +kernel

theorem ok_root_10_9_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.l suffix7848 = some suffix7849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.l ([3461923408851189766] ++ tail) = some tail from by
      intro tail
      rfl) suffix7849
  | decide +kernel

theorem ok_root_10_9_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.r suffix7849 = some suffix7850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7850
  | decide +kernel

theorem ok_root_10_9_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.l suffix7850 = some suffix7851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.l ([3673679856625963014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7851
  | decide +kernel

theorem ok_root_10_9_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.r suffix7851 = some suffix7852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.r ([3309002988440117254] ++ tail) = some tail from by
      intro tail
      rfl) suffix7852
  | decide +kernel

theorem ok_root_10_9_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.l suffix7852 = some suffix7853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.l ([2813608433706786822] ++ tail) = some tail from by
      intro tail
      rfl) suffix7853
  | decide +kernel

theorem ok_root_10_9_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.r suffix7853 = some suffix7854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7854
  | decide +kernel

theorem ok_root_10_9_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.l suffix7854 = some suffix7887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.l ([0, 559, 1, 319, 2759797214365999110, 559, 2174506048157384710, 559, 2147528327854555142, 559, 2894861188207198214, 319, 319, 559, 559, 559, 559, 2813699865558007814, 1, 319, 1, 2156412622199332870, 1, 559, 2129443672228126726, 3056823657472573446, 2840747782831554566, 319, 319, 559, 2192476569188712454, 559, 2147493246486200326] ++ tail) = some tail from by
      intro tail
      rfl) suffix7887
  | decide +kernel

theorem ok_root_10_9_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.r suffix7887 = some suffix7888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.r ([2642642811347877894] ++ tail) = some tail from by
      intro tail
      rfl) suffix7888
  | decide +kernel

theorem ok_root_10_9_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.l suffix7888 = some suffix7901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.l ([0, 527, 527, 3727705073538985990, 527, 527, 3916240522342642318, 3916583776330207238, 4006593990042939518, 1, 527, 527, 527] ++ tail) = some tail from by
      intro tail
      rfl) suffix7901
  | decide +kernel

theorem ok_root_10_9_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.r suffix7901 = some suffix7902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.r ([3556516455781466118] ++ tail) = some tail from by
      intro tail
      rfl) suffix7902
  | decide +kernel

theorem ok_root_10_9_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.l suffix7902 = some suffix7935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.l ([0, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix7935
  | decide +kernel

theorem ok_root_10_9_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.r suffix7935 = some suffix7936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.r ([3826837213563564038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7936
  | decide +kernel

theorem ok_root_10_9_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.l suffix7936 = some suffix7957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.l ([0, 3353968916441120774, 559, 3083933190304956422, 559, 2246607862960357382, 527, 527, 559, 4610971796559520538, 3254784364838117382, 1587, 3011783413392302086, 2372436368457162758, 559, 2255483206677258246, 1587, 1587, 4610078860377174642, 1587, 4610651078588481974] ++ tail) = some tail from by
      intro tail
      rfl) suffix7957
  | decide +kernel

theorem ok_root_10_9_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.r suffix7957 = some suffix7958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.r ([2912727242354155526] ++ tail) = some tail from by
      intro tail
      rfl) suffix7958
  | decide +kernel

theorem ok_root_10_9_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.l suffix7958 = some suffix7991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.l ([0, 527, 527, 319, 319, 559, 559, 559, 559, 527, 527, 319, 319, 527, 527, 527, 527, 559, 3083862778661478406, 319, 319, 559, 2228514239526182918, 319, 559, 527, 527, 319, 319, 559, 527, 527, 527] ++ tail) = some tail from by
      intro tail
      rfl) suffix7991
  | decide +kernel

theorem ok_root_10_9_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.r suffix7991 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.r ([0, 2930925083640258566, 527, 2183636427006984198, 2174681832595603462, 527, 527, 527, 527, 527, 527, 2876802903654809606, 527, 2786827582315167750, 2192520566808494086, 2165560412921921542, 2165569183236784134, 527, 527, 527, 2201554317492199430, 527, 527] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_10_9_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.l suffix8014 = some suffix8015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8015
  | decide +kernel

theorem ok_root_10_9_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.r suffix8015 = some suffix8015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8015
  | decide +kernel

theorem ok_root_10_9_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.l suffix8015 = some suffix8016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.l ([3362668351224496134] ++ tail) = some tail from by
      intro tail
      rfl) suffix8016
  | decide +kernel

theorem ok_root_10_9_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.r suffix8016 = some suffix8017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8017
  | decide +kernel

theorem ok_root_10_9_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.l suffix8017 = some suffix8018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.l ([2669229697881292806] ++ tail) = some tail from by
      intro tail
      rfl) suffix8018
  | decide +kernel

theorem ok_root_10_9_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.r suffix8018 = some suffix8019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8019
  | decide +kernel

theorem ok_root_10_9_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.l suffix8019 = some suffix8046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.l ([0, 1, 1015, 1, 1, 1, 2066314284372869126, 1, 1015, 1, 319, 319, 1015, 1, 1015, 2138398197928476678, 1015, 1, 1015, 1, 1015, 1015, 1015, 1015, 1, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix8046
  | decide +kernel

theorem ok_root_10_9_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.r suffix8046 = some suffix8047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.r ([2516291728225443846] ++ tail) = some tail from by
      intro tail
      rfl) suffix8047
  | decide +kernel

theorem ok_root_10_9_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.l suffix8047 = some suffix8048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.l ([3745105157993721862] ++ tail) = some tail from by
      intro tail
      rfl) suffix8048
  | decide +kernel

theorem ok_root_10_9_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.r suffix8048 = some suffix8049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8049
  | decide +kernel

theorem ok_root_10_9_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.l suffix8049 = some suffix8081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.l ([0, 1015, 1, 319, 319, 1015, 1015, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 1015, 1015, 1015, 1015, 1015, 319, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix8081
  | decide +kernel

theorem ok_root_10_9_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.r suffix8081 = some suffix8082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.r ([3461729860637925382] ++ tail) = some tail from by
      intro tail
      rfl) suffix8082
  | decide +kernel

theorem ok_root_10_9_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.l suffix8082 = some suffix8106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.l ([0, 1, 1015, 1, 1, 3822292892103708678, 1, 3781212930938449926, 1015, 3299732314299129862, 2597190383072722950, 1587, 4610317218013360138, 1, 1015, 1, 1, 1015, 1, 1015, 1, 2552013623608090630, 1015, 2336200957791887366] ++ tail) = some tail from by
      intro tail
      rfl) suffix8106
  | decide +kernel

theorem ok_root_10_9_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.r suffix8106 = some suffix8107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.r ([2759284132669358086] ++ tail) = some tail from by
      intro tail
      rfl) suffix8107
  | decide +kernel

theorem ok_root_10_9_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.l suffix8107 = some suffix8140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.l ([0, 1015, 1015, 319, 319, 1015, 2228391197261209606, 559, 1015, 1015, 527, 319, 319, 1015, 1015, 559, 527, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix8140
  | decide +kernel

theorem ok_root_10_9_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.r suffix8140 = some suffix8169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.r ([0, 1, 2858744524713779206, 1, 1, 2165446166749954054, 1, 3038760974856921094, 1, 527, 527, 2219419268269424646, 1, 527, 2147484604902916102, 1, 1015, 1, 1, 1015, 1, 1, 1, 1015, 1, 1, 1, 1015, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8169
  | decide +kernel

theorem ok_root_10_9_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_3.l suffix7847 = some suffix8169 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.l T4_9.l T5_3.l suffix7848 = some suffix8169
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8014)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7888)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7849)
            · exact ok_root_10_9_3_b16_b0
            · exact ok_root_10_9_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
            · exact ok_root_10_9_3_b16_b2
            · exact ok_root_10_9_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7853)
            · exact ok_root_10_9_3_b16_b4
            · exact ok_root_10_9_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7887)
            · exact ok_root_10_9_3_b16_b6
            · exact ok_root_10_9_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7901)
            · exact ok_root_10_9_3_b16_b8
            · exact ok_root_10_9_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
            · exact ok_root_10_9_3_b16_b10
            · exact ok_root_10_9_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
            · exact ok_root_10_9_3_b16_b12
            · exact ok_root_10_9_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7991)
            · exact ok_root_10_9_3_b16_b14
            · exact ok_root_10_9_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8015)
            · exact ok_root_10_9_3_b16_b16
            · exact ok_root_10_9_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
            · exact ok_root_10_9_3_b16_b18
            · exact ok_root_10_9_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
            · exact ok_root_10_9_3_b16_b20
            · exact ok_root_10_9_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8046)
            · exact ok_root_10_9_3_b16_b22
            · exact ok_root_10_9_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8048)
            · exact ok_root_10_9_3_b16_b24
            · exact ok_root_10_9_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
            · exact ok_root_10_9_3_b16_b26
            · exact ok_root_10_9_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
            · exact ok_root_10_9_3_b16_b28
            · exact ok_root_10_9_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
            · exact ok_root_10_9_3_b16_b30
            · exact ok_root_10_9_3_b16_b31

theorem ok_root_10_9_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_3.r suffix8169 = some suffix8174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_3.r ([0, 3462199867650023430, 2750843517287669766, 1, 2606390117650120710] ++ tail) = some tail from by
      intro tail
      rfl) suffix8174
  | decide +kernel

theorem ok_root_10_9_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l suffix8175 = some suffix8176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l ([3601498722266165702] ++ tail) = some tail from by
      intro tail
      rfl) suffix8176
  | decide +kernel

theorem ok_root_10_9_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r suffix8176 = some suffix8177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r ([3475754243488526342] ++ tail) = some tail from by
      intro tail
      rfl) suffix8177
  | decide +kernel

theorem ok_root_10_9_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l suffix8177 = some suffix8178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l ([3344556049027818522] ++ tail) = some tail from by
      intro tail
      rfl) suffix8178
  | decide +kernel

theorem ok_root_10_9_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r suffix8178 = some suffix8179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r ([3308879095956161118] ++ tail) = some tail from by
      intro tail
      rfl) suffix8179
  | decide +kernel

theorem ok_root_10_9_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l suffix8179 = some suffix8212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 2111560991909871622, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8212
  | decide +kernel

theorem ok_root_10_9_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r suffix8212 = some suffix8213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r ([2561771120074260486] ++ tail) = some tail from by
      intro tail
      rfl) suffix8213
  | decide +kernel

theorem ok_root_10_9_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l suffix8213 = some suffix8246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8246
  | decide +kernel

theorem ok_root_10_9_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r suffix8246 = some suffix8247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r ([2426961550328840198] ++ tail) = some tail from by
      intro tail
      rfl) suffix8247
  | decide +kernel

theorem ok_root_10_9_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l suffix8247 = some suffix8280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8280
  | decide +kernel

theorem ok_root_10_9_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r suffix8280 = some suffix8310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r ([0, 319, 319, 319, 527, 319, 319, 319, 527, 319, 319, 319, 527, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 527, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8310
  | decide +kernel

theorem ok_root_10_9_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l suffix8310 = some suffix8343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8343
  | decide +kernel

theorem ok_root_10_9_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.r suffix8343 = some suffix8371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8371
  | decide +kernel

theorem ok_root_10_9_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.l suffix8371 = some suffix8404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8404
  | decide +kernel

theorem ok_root_10_9_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.r suffix8404 = some suffix8437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.r ([0, 319, 2895019148594225158, 319, 319, 319, 2147704060736454662, 319, 319, 319, 527, 319, 319, 319, 527, 319, 319, 319, 319, 319, 319, 319, 2138591437164167174, 319, 319, 319, 319, 319, 319, 319, 527, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8437
  | decide +kernel

theorem ok_root_10_9_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.l suffix8437 = some suffix8470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8470
  | decide +kernel

theorem ok_root_10_9_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.r suffix8470 = some suffix8503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8503
  | decide +kernel

theorem ok_root_10_9_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l suffix8503 = some suffix8504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l ([3520328891412680710] ++ tail) = some tail from by
      intro tail
      rfl) suffix8504
  | decide +kernel

theorem ok_root_10_9_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r suffix8504 = some suffix8505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r ([3173754416908804102] ++ tail) = some tail from by
      intro tail
      rfl) suffix8505
  | decide +kernel

theorem ok_root_10_9_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l suffix8505 = some suffix8506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l ([3493201225312342390] ++ tail) = some tail from by
      intro tail
      rfl) suffix8506
  | decide +kernel

theorem ok_root_10_9_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r suffix8506 = some suffix8507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r ([3299933753072140294] ++ tail) = some tail from by
      intro tail
      rfl) suffix8507
  | decide +kernel

theorem ok_root_10_9_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l suffix8507 = some suffix8540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 2048370125842432006, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 1, 319, 319, 1015, 1, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8540
  | decide +kernel

theorem ok_root_10_9_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r suffix8540 = some suffix8541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r ([2399307857379033094] ++ tail) = some tail from by
      intro tail
      rfl) suffix8541
  | decide +kernel

theorem ok_root_10_9_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l suffix8541 = some suffix8573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8573
  | decide +kernel

theorem ok_root_10_9_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r suffix8573 = some suffix8574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r ([2210332260234772486] ++ tail) = some tail from by
      intro tail
      rfl) suffix8574
  | decide +kernel

theorem ok_root_10_9_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l suffix8574 = some suffix8607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8607
  | decide +kernel

theorem ok_root_10_9_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r suffix8607 = some suffix8608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r ([3655419167755145222] ++ tail) = some tail from by
      intro tail
      rfl) suffix8608
  | decide +kernel

theorem ok_root_10_9_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l suffix8608 = some suffix8641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix8641
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
