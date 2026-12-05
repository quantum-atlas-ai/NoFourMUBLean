import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_00.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_6_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_11.l suffix11826 = some suffix12799 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.r T4_6.l T5_11.l suffix11827 = some suffix12799
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12354)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12091)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
            · exact ok_root_7_6_11_b28_b0
            · exact ok_root_7_6_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11926)
            · exact ok_root_7_6_11_b28_b2
            · exact ok_root_7_6_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11992)
            · exact ok_root_7_6_11_b28_b4
            · exact ok_root_7_6_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12058)
            · exact ok_root_7_6_11_b28_b6
            · exact ok_root_7_6_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12124)
            · exact ok_root_7_6_11_b28_b8
            · exact ok_root_7_6_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12190)
            · exact ok_root_7_6_11_b28_b10
            · exact ok_root_7_6_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
            · exact ok_root_7_6_11_b28_b12
            · exact ok_root_7_6_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12321)
            · exact ok_root_7_6_11_b28_b14
            · exact ok_root_7_6_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12570)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12387)
            · exact ok_root_7_6_11_b28_b16
            · exact ok_root_7_6_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12449)
            · exact ok_root_7_6_11_b28_b18
            · exact ok_root_7_6_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12505)
            · exact ok_root_7_6_11_b28_b20
            · exact ok_root_7_6_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
            · exact ok_root_7_6_11_b28_b22
            · exact ok_root_7_6_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12597)
            · exact ok_root_7_6_11_b28_b24
            · exact ok_root_7_6_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12661)
            · exact ok_root_7_6_11_b28_b26
            · exact ok_root_7_6_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
            · exact ok_root_7_6_11_b28_b28
            · exact ok_root_7_6_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12766)
            · exact ok_root_7_6_11_b28_b30
            · exact ok_root_7_6_11_b28_b31

theorem ok_root_7_6_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_11.r suffix12799 = some suffix12921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_11.r ([0, 4610608829716641986, 3970873056050686514, 3846070177997716958, 3521590613278301806, 4611177065995829750, 0, 575, 967, 575, 575, 575, 967, 575, 575, 967, 967, 247, 4609777436892001986, 575, 967, 247, 575, 967, 967, 575, 13, 575, 967, 575, 575, 967, 4609786413231076986, 575, 4609759758764746498, 967, 967, 575, 575, 4223188984577239130, 3391110532576566374, 0, 575, 967, 575, 575, 967, 575, 967, 967, 967, 247, 575, 967, 967, 575, 967, 967, 967, 575, 575, 967, 967, 575, 967, 967, 967, 575, 575, 967, 967, 575, 967, 3818810596750294222, 4583648477783812554, 3790632313706498714, 3719969224895913550, 3390836690369392198, 0, 21, 435, 967, 435, 4609980442086532546, 4609848243211331082, 4350473327530761302, 967, 4611039579989342954, 435, 435, 4609953650072299194, 435, 0, 435, 435, 13, 435, 967, 435, 967, 4609759973236475530, 4609795114751010506, 575, 4591736486777423690, 435, 967, 435, 4169255739682880226, 435, 435, 435, 435, 435, 435, 435, 4313564441486400290, 435, 4097171757290515210, 4024925047613761770, 3192679461499120702, 3102826585298390558, 3656549068602272974] ++ tail) = some tail from by
      intro tail
      rfl) suffix12921
  | decide +kernel

theorem ok_root_7_6_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l suffix12922 = some suffix12955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l ([0, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix12955
  | decide +kernel

theorem ok_root_7_6_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r suffix12955 = some suffix12985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 575, 575, 435, 435, 575, 435, 435, 575, 575, 435, 435, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix12985
  | decide +kernel

theorem ok_root_7_6_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l suffix12985 = some suffix13003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13003
  | decide +kernel

theorem ok_root_7_6_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r suffix13003 = some suffix13014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13014
  | decide +kernel

theorem ok_root_7_6_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l suffix13014 = some suffix13047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 575, 575, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13047
  | decide +kernel

theorem ok_root_7_6_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r suffix13047 = some suffix13080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 575, 435, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13080
  | decide +kernel

theorem ok_root_7_6_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l suffix13080 = some suffix13081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l ([1454148482245349374] ++ tail) = some tail from by
      intro tail
      rfl) suffix13081
  | decide +kernel

theorem ok_root_7_6_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r suffix13081 = some suffix13082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r ([2372671331308105358] ++ tail) = some tail from by
      intro tail
      rfl) suffix13082
  | decide +kernel

theorem ok_root_7_6_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l suffix13082 = some suffix13115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 575, 435, 575, 575, 435, 435, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13115
  | decide +kernel

theorem ok_root_7_6_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r suffix13115 = some suffix13148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r ([0, 575, 575, 575, 575, 575, 247, 575, 575, 247, 247, 247, 247, 247, 247, 247, 247, 435, 575, 575, 575, 435, 435, 575, 575, 575, 575, 575, 575, 435, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13148
  | decide +kernel

theorem ok_root_7_6_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l suffix13148 = some suffix13174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13174
  | decide +kernel

theorem ok_root_7_6_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r suffix13174 = some suffix13204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 247, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13204
  | decide +kernel

theorem ok_root_7_6_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l suffix13204 = some suffix13237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 575, 575, 435, 575, 575, 575, 435, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13237
  | decide +kernel

theorem ok_root_7_6_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r suffix13237 = some suffix13270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r ([0, 575, 575, 575, 575, 575, 575, 575, 575, 247, 247, 247, 247, 575, 247, 575, 247, 435, 435, 575, 575, 435, 575, 575, 575, 435, 575, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix13270
  | decide +kernel

theorem ok_root_7_6_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l suffix13270 = some suffix13271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l ([422824944589709246] ++ tail) = some tail from by
      intro tail
      rfl) suffix13271
  | decide +kernel

theorem ok_root_7_6_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r suffix13271 = some suffix13272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r ([1508384951293726718] ++ tail) = some tail from by
      intro tail
      rfl) suffix13272
  | decide +kernel

theorem ok_root_7_6_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l suffix13272 = some suffix13291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix13291
  | decide +kernel

theorem ok_root_7_6_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r suffix13291 = some suffix13307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix13307
  | decide +kernel

theorem ok_root_7_6_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l suffix13307 = some suffix13308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.l ([2110235498678971766] ++ tail) = some tail from by
      intro tail
      rfl) suffix13308
  | decide +kernel

theorem ok_root_7_6_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r suffix13308 = some suffix13309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.r.r T5_11.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13309
  | decide +kernel

theorem ok_root_7_6_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l suffix13309 = some suffix13310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.l ([1859376112214634302] ++ tail) = some tail from by
      intro tail
      rfl) suffix13310
  | decide +kernel

theorem ok_root_7_6_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r suffix13310 = some suffix13311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.l T5_11.l.r ([2607139986220183414] ++ tail) = some tail from by
      intro tail
      rfl) suffix13311
  | decide +kernel

theorem ok_root_7_6_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l suffix13311 = some suffix13312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.l ([1661217170533273598] ++ tail) = some tail from by
      intro tail
      rfl) suffix13312
  | decide +kernel

theorem ok_root_7_6_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r suffix13312 = some suffix13313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.r.r T5_11.l.r ([2444588187815906894] ++ tail) = some tail from by
      intro tail
      rfl) suffix13313
  | decide +kernel

theorem ok_root_7_6_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l suffix13313 = some suffix13334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 575, 435, 435, 575, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix13334
  | decide +kernel

theorem ok_root_7_6_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r suffix13334 = some suffix13365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.l T5_11.l.r ([0, 435, 435, 435, 575, 435, 435, 435, 435, 435, 435, 575, 575, 435, 435, 435, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 575, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix13365
  | decide +kernel

theorem ok_root_7_6_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l suffix13365 = some suffix13366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.l ([601644332876824270] ++ tail) = some tail from by
      intro tail
      rfl) suffix13366
  | decide +kernel

theorem ok_root_7_6_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r suffix13366 = some suffix13367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.r.r T5_11.l.r ([2236591374993222734] ++ tail) = some tail from by
      intro tail
      rfl) suffix13367
  | decide +kernel

theorem ok_root_7_6_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l suffix13367 = some suffix13396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.l ([0, 435, 435, 435, 435, 435, 435, 575, 435, 435, 435, 575, 435, 435, 435, 575, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix13396
  | decide +kernel

theorem ok_root_7_6_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r suffix13396 = some suffix13429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.l T5_11.l.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix13429
  | decide +kernel

theorem ok_root_7_6_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l suffix13429 = some suffix13430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.l ([855003284265582422] ++ tail) = some tail from by
      intro tail
      rfl) suffix13430
  | decide +kernel

theorem ok_root_7_6_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r suffix13430 = some suffix13431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.r.r T5_11.l.r ([1724452059906461694] ++ tail) = some tail from by
      intro tail
      rfl) suffix13431
  | decide +kernel

theorem ok_root_7_6_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_11.l suffix12921 = some suffix13431 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.r T4_6.r T5_11.l suffix12922 = some suffix13431
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12955)
            · exact ok_root_7_6_11_b30_b0
            · exact ok_root_7_6_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13003)
            · exact ok_root_7_6_11_b30_b2
            · exact ok_root_7_6_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13047)
            · exact ok_root_7_6_11_b30_b4
            · exact ok_root_7_6_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13081)
            · exact ok_root_7_6_11_b30_b6
            · exact ok_root_7_6_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
            · exact ok_root_7_6_11_b30_b8
            · exact ok_root_7_6_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13174)
            · exact ok_root_7_6_11_b30_b10
            · exact ok_root_7_6_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13237)
            · exact ok_root_7_6_11_b30_b12
            · exact ok_root_7_6_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13271)
            · exact ok_root_7_6_11_b30_b14
            · exact ok_root_7_6_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13309)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13291)
            · exact ok_root_7_6_11_b30_b16
            · exact ok_root_7_6_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13308)
            · exact ok_root_7_6_11_b30_b18
            · exact ok_root_7_6_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13310)
            · exact ok_root_7_6_11_b30_b20
            · exact ok_root_7_6_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
            · exact ok_root_7_6_11_b30_b22
            · exact ok_root_7_6_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
            · exact ok_root_7_6_11_b30_b24
            · exact ok_root_7_6_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13366)
            · exact ok_root_7_6_11_b30_b26
            · exact ok_root_7_6_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13396)
            · exact ok_root_7_6_11_b30_b28
            · exact ok_root_7_6_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13430)
            · exact ok_root_7_6_11_b30_b30
            · exact ok_root_7_6_11_b30_b31

theorem ok_root_7_6_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_11.r suffix13431 = some suffix13525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_11.r ([0, 3425726395024198338, 13, 3120277665757883798, 13, 0, 575, 575, 575, 575, 575, 575, 575, 247, 575, 247, 575, 247, 247, 247, 247, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 3574406755504392594, 2876225667842788034, 0, 575, 575, 575, 575, 575, 575, 575, 575, 247, 247, 247, 247, 247, 575, 247, 247, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 3300377670588886142, 2525740942277668254, 13, 13, 3057121717766434166, 0, 575, 435, 575, 575, 575, 575, 575, 575, 575, 575, 435, 575, 435, 575, 575, 13, 13, 2814279181018189382, 3237230518682053750, 2579669788529872246] ++ tail) = some tail from by
      intro tail
      rfl) suffix13525
  | decide +kernel

theorem ok_root_7_6_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_11.v) T1_9 T2_0 T3_7 T4_6 T5_11 suffix7563 = some suffix13525 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_0 T3_7 T4_6 T5_11 suffix7564 = some suffix13525
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7721)
            · exact ok_root_7_6_11_b0
            · exact ok_root_7_6_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
            · exact ok_root_7_6_11_b2
            · exact ok_root_7_6_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
            · exact ok_root_7_6_11_b4
            · exact ok_root_7_6_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
            · exact ok_root_7_6_11_b6
            · exact ok_root_7_6_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8724)
            · exact ok_root_7_6_11_b8
            · exact ok_root_7_6_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9091)
            · exact ok_root_7_6_11_b10
            · exact ok_root_7_6_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
            · exact ok_root_7_6_11_b12
            · exact ok_root_7_6_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10919)
            · exact ok_root_7_6_11_b14
            · exact ok_root_7_6_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11100)
            · exact ok_root_7_6_11_b16
            · exact ok_root_7_6_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
            · exact ok_root_7_6_11_b18
            · exact ok_root_7_6_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
            · exact ok_root_7_6_11_b20
            · exact ok_root_7_6_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11325)
            · exact ok_root_7_6_11_b22
            · exact ok_root_7_6_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11691)
            · exact ok_root_7_6_11_b24
            · exact ok_root_7_6_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11821)
            · exact ok_root_7_6_11_b26
            · exact ok_root_7_6_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12799)
            · exact ok_root_7_6_11_b28
            · exact ok_root_7_6_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13431)
            · exact ok_root_7_6_11_b30
            · exact ok_root_7_6_11_b31

theorem ok_root_7_6 : run_root_7 T4_6 suffix2839 = some suffix13525 := by
  have h12 : allH [] run_root_7_6 suffix13525 = some suffix13525 := rfl
  have h11 := prepend (f := run_root_7_6) ok_root_7_6_11 h12
  have h10 := prepend (f := run_root_7_6) ok_root_7_6_10 h11
  have h9 := prepend (f := run_root_7_6) ok_root_7_6_9 h10
  have h8 := prepend (f := run_root_7_6) ok_root_7_6_8 h9
  have h7 := prepend (f := run_root_7_6) ok_root_7_6_7 h8
  have h6 := prepend (f := run_root_7_6) ok_root_7_6_6 h7
  have h5 := prepend (f := run_root_7_6) ok_root_7_6_5 h6
  have h4 := prepend (f := run_root_7_6) ok_root_7_6_4 h5
  have h3 := prepend (f := run_root_7_6) ok_root_7_6_3 h4
  have h2 := prepend (f := run_root_7_6) ok_root_7_6_2 h3
  have h1 := prepend (f := run_root_7_6) ok_root_7_6_1 h2
  have h0 := prepend (f := run_root_7_6) ok_root_7_6_0 h1
  exact h0

theorem ok_root_7_7 : run_root_7 T4_7 suffix13525 = some suffix13587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0, 0, 2947398547854936010, 2685310297604401778, 1076368009950186510, 0, 1157904929389591694, 195976959869587390, 6070750707866330, 0, 6924185443195826, 21, 6810368482867890, 7187144153742974, 0, 1914962356339695050, 0, 0, 1352461046613424442, 13, 5938749711906810, 1632317378680371242, 347882051283712194, 2019495004911683786, 2001916198335350762, 0, 701013436438326678, 2281776905602550682, 549021749164462078, 1931336160502541894, 7196658134989634, 1097488533287701518, 21, 567202895555670014, 1290738696801119558, 13, 936216753043312638, 2111321815881141750, 7169818725268606, 1525154575826086934, 8238701560921798, 1044364527890263950, 0, 13, 13, 2255349043194547478, 13, 1983818050770569914, 13, 0, 13, 1237834593704095742, 13, 7090026630331934, 1840239423840381974, 80445437977698302, 1390930592940117790, 1669969051875258038, 0, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13587
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix13587 = some suffix13593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([2137450612078365298, 2948292059913771666, 4114490707069112326, 0, 0, 889935923186936754] ++ tail) = some tail from by
      intro tail
      rfl) suffix13593
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix13593 = some suffix13597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([1290379098233650146, 2416605031085120186, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13597
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix13597 = some suffix13597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13597
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix13597 = some suffix13597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13597
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix138 = some suffix13597 := by
  have h12 : allH [] run_root_7 suffix13597 = some suffix13597 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_8.v).add v.v) T1_9 T2_0 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix13597 = some suffix13599 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([2018285012415225854, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13599
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix13599 = some suffix13601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([2947293425088601270, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13601
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix13601 = some suffix13603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3388831060287716494, 3433989841161821590] ++ tail) = some tail from by
      intro tail
      rfl) suffix13603
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix13603 = some suffix13603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13603
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix13603 = some suffix13604 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13604
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix13604 = some suffix13640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0, 0, 1904220239413407046, 0, 2291749520713711102, 5, 1751124257541917950, 2174655956172058006, 2255527063619841414, 2616069879988411982, 1841081754851372222, 2156491895232548158, 0, 1751115504398593222, 9, 1832092207912209550, 2461879394422016994, 0, 9, 2507807498352061902, 9, 9, 9, 2318063187609701162, 0, 3192390616549956902, 2615753976554220362, 2912823927977135182, 0, 9, 9, 9, 9, 9, 3057185355118127786] ++ tail) = some tail from by
      intro tail
      rfl) suffix13640
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix13640 = some suffix13873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 2424646524796431558, 0, 1371894390655798694, 0, 0, 1652124033008479678, 1183644316214725862, 945058977411353918, 1796089532884397390, 1426741793040682150, 1237687254045330670, 0, 2048660444844084870, 2553379910270369686, 1814596143235362574, 2337277153362378750, 1517024874640289134, 1940547717047905822, 1273935876080037334, 1706465849022942878, 2075497204396158462, 2454063138057842398, 1, 2301081153208315774, 1652018393993211166, 1976435673499594166, 1462972599551290750, 1796405814275919414, 0, 0, 1008346471568977478, 1463403144252509998, 1, 1607386305033883326, 2138398555223977342, 809537924405734670, 0, 1116072798337641686, 1498984139391380806, 845944669956656438, 1237871954818567614, 1125044890529688766, 809871969781992758, 1336669877802699934, 1624996856358530302, 1125088553167424750, 1417919079811034478, 1562025463203867966, 1327645172261235846, 764712871155920030, 1071010259166235886, 7831031628328278, 0, 530806933581041054, 954250551022071350, 567099123764293326, 431675042530209206, 872983619388927302, 1183846068008594910, 882236628211871334, 21, 764862121269382494, 368668370514300390, 1786959454615325894, 0, 0, 2102386800635768206, 2390827990961851990, 1, 1778039932823153886, 2021366047937776990, 1625014147897093422, 1877356198229937622, 9, 1958332996232777094, 0, 1724365486006832726, 2255263240959159438, 1651495241207303198, 0, 9, 1733012792772005054, 1336696068513418422, 1561963821833383206, 9, 1661051826908343542, 9, 1273619371350510774, 9, 1697010177873849574, 9, 0, 1134121925953015046, 1363902014863838614, 1134350151925149206, 1026009232516427038, 710862674278002070, 1534977167923252558, 1246632760390012126, 2057025761237445646, 1750974285874596966, 0, 2805616648005107654, 2184048367436533758, 0, 1967551765575773654, 1724453893613129334, 2319254018830851974, 1580031400627498246, 1282881605762846118, 1832549080762977862, 2003466118896430462, 2481120031863328310, 1805404260387302926, 2310097234455457534, 1814332406474018246, 1697045714432920774, 2129584543598439718, 1444923128338845014, 1913508252220100070, 1588994327359589710, 2904818761964617086, 0, 1454360777805598486, 2103133631124066302, 1134780791115542478, 945225776761155142, 1526435912489930526, 495023911770558206, 1161819860823519230, 1598370335455923886, 2139127140591292382, 1337328347828621158, 1976979592671088638, 1679312206784572942, 1165814103082855918, 1661438288065367726, 819177428745752214, 1373392221845483422, 1408938174346104214, 1724313027276074542, 0, 2778708098470068222, 2310342953837899742, 2121120988712833022, 0, 2354843234537549326, 2796512227871383302, 2237872471700770486, 2724630087542583278, 9, 2246756517063495238, 2643380602066620246, 0, 2120945616314675054, 2625506537561706494, 2165849662603316990, 0, 2039398090172878126, 2426936047307247046, 1877365037272608190, 2300958059445931654, 9, 1868313994991701366, 2129680845355240990, 1787056048429943950, 2156509315620154590, 1579969475789409550, 1967454639185866126, 9, 1931338027265568118, 9, 2399791278471163238, 1949343423523786094, 2300834905553907230, 9, 9, 9, 9, 1706008632575151310, 2030417030089297214, 9, 9, 0, 2868789221748883366, 2625147216059501910, 2481154786739031622, 2787574912029904678, 9, 2463017234337549790, 3066912309286981342, 9, 0, 1706351113267146326, 2166016762600689510, 1508350720035008270, 2040021062411751422, 1751316989904727486, 2030715753654390398, 1345878854621056414, 1769419083056459350, 1071290969638891078, 1535407407682023222, 1525987741243002190, 1796326606489251286, 1643318336439848518, 1814349509034184198, 2210929604982353654, 1661376298802843318, 2112060952485605374, 1823321781614808438, 1507946808425737558, 1868410279568764414, 1273873727903837686, 1688433003629719262, 9, 1859324198944591246, 1733346314162482686, 0, 2751677584219795454, 2337223796925763430, 3003896618216951702, 2184162475624959998, 2129794911096721054, 2733645490302717950, 2355106262630059758, 2967814984401547118, 2247195157854138366, 13, 2147738923682311742, 2201272727499705438, 1949281876642622686] ++ tail) = some tail from by
      intro tail
      rfl) suffix13873
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix13873 = some suffix13883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 6020106105630422, 0, 7966452647718198, 8493577201549190, 0, 333077261751205774, 1895122645765434494, 1134480500550917806, 2111225058866801734] ++ tail) = some tail from by
      intro tail
      rfl) suffix13883
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix13883 = some suffix13884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([4447889551112803634] ++ tail) = some tail from by
      intro tail
      rfl) suffix13884
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix13884 = some suffix13884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13884
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix13884 = some suffix13885 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix13885
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix13885 = some suffix13887 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([1446863640375541758, 2524763197836106674] ++ tail) = some tail from by
      intro tail
      rfl) suffix13887
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix13597 = some suffix13887 := by
  have h12 : allH [] run_root_8 suffix13887 = some suffix13887 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix13887 = some suffix13933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 960735145693745150, 996688905368702974, 0, 0, 3217280067802885278, 3298872799422061506, 3451792936650415110, 3209064972185345342, 3181673972874198390, 0, 3036969592595176934, 0, 0, 9, 3582652566707641298, 3735643055525469146, 3272123810874891210, 3280963901542218690, 3254109197617572506, 0, 3163359854368344978, 3244680077955410834, 3263028470302009874, 0, 0, 0, 0, 9, 2794495787971275578, 0, 1281338948317663230, 1696549602759360502, 2381320978199224006, 0, 2785945689200741242, 0, 2353459606527962470, 0, 0, 2372445462214729198, 2317685591264488378, 2227569774710234074, 2119491870710045838, 1894224687949421926, 1087912997340381182] ++ tail) = some tail from by
      intro tail
      rfl) suffix13933
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_10.v).add v.v) T1_9 T2_0 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix13933 = some suffix13935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([168643090043137790, 6301341741796870] ++ tail) = some tail from by
      intro tail
      rfl) suffix13935
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix13935 = some suffix13939 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 2380366958162259150, 0, 1965490632245792126] ++ tail) = some tail from by
      intro tail
      rfl) suffix13939
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix13939 = some suffix13947 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 2776797803997408066, 0, 9, 2641452406564309818, 9, 2713615442049771882, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13947
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
