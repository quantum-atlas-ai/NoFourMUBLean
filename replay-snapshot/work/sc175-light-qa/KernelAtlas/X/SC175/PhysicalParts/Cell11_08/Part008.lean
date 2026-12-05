import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_08.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_8_11_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.l suffix8310 = some suffix8343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 959, 39, 39, 39, 39, 39, 39, 39, 959, 39, 959, 39, 255, 39, 39, 39, 959, 959, 959, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8343
  | decide +kernel

theorem ok_root_3_8_11_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.r suffix8343 = some suffix8376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8376
  | decide +kernel

theorem ok_root_3_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_11.l suffix7543 = some suffix8376 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_8.l T5_11.l suffix7544 = some suffix8376
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7577)
            · exact ok_root_3_8_11_b0_b0
            · exact ok_root_3_8_11_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7643)
            · exact ok_root_3_8_11_b0_b2
            · exact ok_root_3_8_11_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_3_8_11_b0_b4
            · exact ok_root_3_8_11_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7775)
            · exact ok_root_3_8_11_b0_b6
            · exact ok_root_3_8_11_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
            · exact ok_root_3_8_11_b0_b8
            · exact ok_root_3_8_11_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7907)
            · exact ok_root_3_8_11_b0_b10
            · exact ok_root_3_8_11_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7973)
            · exact ok_root_3_8_11_b0_b12
            · exact ok_root_3_8_11_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8039)
            · exact ok_root_3_8_11_b0_b14
            · exact ok_root_3_8_11_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_3_8_11_b0_b16
            · exact ok_root_3_8_11_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
            · exact ok_root_3_8_11_b0_b18
            · exact ok_root_3_8_11_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
            · exact ok_root_3_8_11_b0_b20
            · exact ok_root_3_8_11_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8207)
            · exact ok_root_3_8_11_b0_b22
            · exact ok_root_3_8_11_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
            · exact ok_root_3_8_11_b0_b24
            · exact ok_root_3_8_11_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8275)
            · exact ok_root_3_8_11_b0_b26
            · exact ok_root_3_8_11_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8309)
            · exact ok_root_3_8_11_b0_b28
            · exact ok_root_3_8_11_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
            · exact ok_root_3_8_11_b0_b30
            · exact ok_root_3_8_11_b0_b31

theorem ok_root_3_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_11.r suffix8376 = some suffix8472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_11.r ([0, 3170542527218035354, 3206571204145678930, 0, 39, 2945362786225040162, 39, 2747239750016994290, 39, 3134513867478796850, 39, 2972384461080742642, 39, 2945362631941450658, 39, 2792240399112154206, 39, 3089477734084586210, 39, 2963377081822890890, 39, 2747327710725245754, 39, 2495354829876882362, 39, 2963403735748848242, 39, 2711422058790685426, 39, 2810254874646170570, 39, 2594205323591429214, 39, 2954369976789297930, 39, 39, 3098485010363632442, 3449765497923373346, 3368700661840316762, 0, 39, 79, 39, 79, 79, 79, 79, 79, 39, 3242600035499223570, 39, 79, 79, 79, 39, 79, 39, 3161535662329612674, 39, 79, 79, 79, 79, 79, 39, 3107492286793869890, 39, 2954370079637990130, 39, 3269621787480025450, 39, 79, 3305650421382335018, 3116499117410544514, 3152527845777222418, 2900326592726199526, 3071463198345563090, 3278628540711955082, 3242599735170173546, 3125506350656162762, 3188556659707808546, 2954370113754663658, 3071463446724668042, 2522446795974487026, 2891337345424919450, 3224585910983387554, 2891522062900669194, 3116499579955251874, 2945362597296835466, 3044441617518381842, 2630146159474715910, 2909333851741932538, 3116499237032815266, 3143520714772753010, 2882312373763181582, 3044441711638776650] ++ tail) = some tail from by
      intro tail
      rfl) suffix8472
  | decide +kernel

theorem ok_root_3_8_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l suffix8473 = some suffix8506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8506
  | decide +kernel

theorem ok_root_3_8_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r suffix8506 = some suffix8539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8539
  | decide +kernel

theorem ok_root_3_8_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l suffix8539 = some suffix8540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l ([7717060442590902] ++ tail) = some tail from by
      intro tail
      rfl) suffix8540
  | decide +kernel

theorem ok_root_3_8_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r suffix8540 = some suffix8541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r ([601199209984487422] ++ tail) = some tail from by
      intro tail
      rfl) suffix8541
  | decide +kernel

theorem ok_root_3_8_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l suffix8541 = some suffix8574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l ([0, 39, 39, 79, 39, 79, 39, 79, 79, 39, 39, 39, 39, 39, 39, 79, 79, 39, 39, 7950165213072462, 39, 79, 39, 9, 79, 39, 39, 39, 39, 39, 39, 959, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8574
  | decide +kernel

theorem ok_root_3_8_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r suffix8574 = some suffix8607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r ([0, 39, 39, 39, 79, 39, 79, 79, 79, 39, 39, 39, 39, 39, 39, 39, 79, 39, 39, 39, 39, 39, 39, 79, 79, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8607
  | decide +kernel

theorem ok_root_3_8_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l suffix8607 = some suffix8608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l ([1985490521121820434] ++ tail) = some tail from by
      intro tail
      rfl) suffix8608
  | decide +kernel

theorem ok_root_3_8_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r suffix8608 = some suffix8634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 9, 9, 79, 79, 79, 79, 79, 79, 79, 79, 9, 79, 9, 79, 79, 9, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix8634
  | decide +kernel

theorem ok_root_3_8_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l suffix8634 = some suffix8663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8663
  | decide +kernel

theorem ok_root_3_8_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r suffix8663 = some suffix8693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8693
  | decide +kernel

theorem ok_root_3_8_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l suffix8693 = some suffix8694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l ([88438858246066174] ++ tail) = some tail from by
      intro tail
      rfl) suffix8694
  | decide +kernel

theorem ok_root_3_8_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r suffix8694 = some suffix8695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r ([1033095985491005438] ++ tail) = some tail from by
      intro tail
      rfl) suffix8695
  | decide +kernel

theorem ok_root_3_8_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l suffix8695 = some suffix8728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l ([0, 39, 39, 39, 39, 39, 39, 959, 39, 39, 39, 959, 39, 959, 39, 959, 959, 39, 39, 39, 39, 39, 39, 959, 39, 39, 39, 39, 39, 39, 39, 959, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8728
  | decide +kernel

theorem ok_root_3_8_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r suffix8728 = some suffix8761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8761
  | decide +kernel

theorem ok_root_3_8_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l suffix8761 = some suffix8780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l ([0, 1, 1, 959, 959, 1, 1, 959, 959, 1, 7084407540010958, 959, 959, 1, 959, 959, 959, 959, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8780
  | decide +kernel

theorem ok_root_3_8_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r suffix8780 = some suffix8807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r ([0, 799014255139655678, 79, 1, 79, 79, 1, 79, 1, 1, 959, 79, 1, 1, 39, 39, 1, 79, 79, 9, 9, 39, 39, 959, 959, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8807
  | decide +kernel

theorem ok_root_3_8_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l suffix8807 = some suffix8808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l ([655506090635160878] ++ tail) = some tail from by
      intro tail
      rfl) suffix8808
  | decide +kernel

theorem ok_root_3_8_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r suffix8808 = some suffix8809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r ([1379811952412740854] ++ tail) = some tail from by
      intro tail
      rfl) suffix8809
  | decide +kernel

theorem ok_root_3_8_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l suffix8809 = some suffix8810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l ([223547399881780670] ++ tail) = some tail from by
      intro tail
      rfl) suffix8810
  | decide +kernel

theorem ok_root_3_8_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r suffix8810 = some suffix8811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8811
  | decide +kernel

theorem ok_root_3_8_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l suffix8811 = some suffix8812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l ([1209299062112447474] ++ tail) = some tail from by
      intro tail
      rfl) suffix8812
  | decide +kernel

theorem ok_root_3_8_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r suffix8812 = some suffix8813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r ([1857052560677497802] ++ tail) = some tail from by
      intro tail
      rfl) suffix8813
  | decide +kernel

theorem ok_root_3_8_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l suffix8813 = some suffix8814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8814
  | decide +kernel

theorem ok_root_3_8_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r suffix8814 = some suffix8815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8815
  | decide +kernel

theorem ok_root_3_8_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l suffix8815 = some suffix8816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l ([195866653486166006] ++ tail) = some tail from by
      intro tail
      rfl) suffix8816
  | decide +kernel

theorem ok_root_3_8_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r suffix8816 = some suffix8817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r ([1289221359953366806] ++ tail) = some tail from by
      intro tail
      rfl) suffix8817
  | decide +kernel

theorem ok_root_3_8_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l suffix8817 = some suffix8818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l ([7181232855322422] ++ tail) = some tail from by
      intro tail
      rfl) suffix8818
  | decide +kernel

theorem ok_root_3_8_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r suffix8818 = some suffix8819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r ([618809426200997870] ++ tail) = some tail from by
      intro tail
      rfl) suffix8819
  | decide +kernel

theorem ok_root_3_8_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l suffix8819 = some suffix8852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l ([0, 39, 39, 39, 39, 39, 39, 959, 39, 39, 39, 959, 39, 959, 39, 959, 39, 39, 39, 959, 39, 959, 39, 959, 959, 959, 39, 959, 39, 959, 39, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix8852
  | decide +kernel

theorem ok_root_3_8_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r suffix8852 = some suffix8885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix8885
  | decide +kernel

theorem ok_root_3_8_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l suffix8885 = some suffix8886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l ([421283631150378750] ++ tail) = some tail from by
      intro tail
      rfl) suffix8886
  | decide +kernel

theorem ok_root_3_8_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r suffix8886 = some suffix8887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r ([1262586403525717654] ++ tail) = some tail from by
      intro tail
      rfl) suffix8887
  | decide +kernel

theorem ok_root_3_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.l T4_8.r T5_11.l suffix8472 = some suffix8887 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_8.r T5_11.l suffix8473 = some suffix8887
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
            · exact ok_root_3_8_11_b2_b0
            · exact ok_root_3_8_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
            · exact ok_root_3_8_11_b2_b2
            · exact ok_root_3_8_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
            · exact ok_root_3_8_11_b2_b4
            · exact ok_root_3_8_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8608)
            · exact ok_root_3_8_11_b2_b6
            · exact ok_root_3_8_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
            · exact ok_root_3_8_11_b2_b8
            · exact ok_root_3_8_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8694)
            · exact ok_root_3_8_11_b2_b10
            · exact ok_root_3_8_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8728)
            · exact ok_root_3_8_11_b2_b12
            · exact ok_root_3_8_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8780)
            · exact ok_root_3_8_11_b2_b14
            · exact ok_root_3_8_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8808)
            · exact ok_root_3_8_11_b2_b16
            · exact ok_root_3_8_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8810)
            · exact ok_root_3_8_11_b2_b18
            · exact ok_root_3_8_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
            · exact ok_root_3_8_11_b2_b20
            · exact ok_root_3_8_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8814)
            · exact ok_root_3_8_11_b2_b22
            · exact ok_root_3_8_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8816)
            · exact ok_root_3_8_11_b2_b24
            · exact ok_root_3_8_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
            · exact ok_root_3_8_11_b2_b26
            · exact ok_root_3_8_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8852)
            · exact ok_root_3_8_11_b2_b28
            · exact ok_root_3_8_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_3_8_11_b2_b30
            · exact ok_root_3_8_11_b2_b31

theorem ok_root_3_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_8.r T5_11.r suffix8887 = some suffix9024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_8.r T5_11.r ([0, 0, 39, 2468245271442115718, 1604213849695202870, 39, 2738320511495539626, 79, 9, 39, 2585092571521977678, 1811053977569074934, 39, 2792240459048881246, 39, 2558141342317538614, 39, 9, 9, 39, 9, 9, 9, 39, 2333207651340004574, 39, 39, 2540267680982289470, 39, 2270262809471929542, 2936355698274454646, 1766422600539025198, 2630427634174487934, 0, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79, 79, 79, 39, 79, 39, 79, 39, 79, 79, 79, 3224585825284852530, 0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 9, 79, 79, 79, 3125506882087472270, 2531049375884189430, 2945362606146211030, 1991180293025636350, 0, 39, 79, 39, 79, 39, 79, 79, 79, 39, 2927348147733617798, 39, 2792240279095983430, 39, 79, 79, 79, 39, 39, 39, 2576190925018991822, 39, 79, 39, 79, 39, 39, 39, 2621103750509653342, 39, 2909333894817270770, 39, 79, 3107492012225842170, 2495082150925324246, 3008413000552156438, 2027534621719342310, 2567456403943885886, 9, 2423736850723548114, 9, 9, 9, 2153239587703115230, 2693161369894137126, 1622289820403068614, 2495249276358012254, 2900326763707796558, 2036321918715399766, 2675270116234276182] ++ tail) = some tail from by
      intro tail
      rfl) suffix9024
  | decide +kernel

theorem ok_root_3_8_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l suffix9025 = some suffix9058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l ([0, 959, 4158486852555370502, 79, 79, 3610014495490052102, 3969652104358875142, 959, 79, 959, 959, 959, 79, 959, 4284543412934205446, 959, 959, 3600656224686288902, 4149084704323768326, 959, 959, 3555769538957479942, 3951356857242013702, 959, 3843393731293835270, 959, 959, 959, 959, 959, 4284148361020657670, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9058
  | decide +kernel

theorem ok_root_3_8_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r suffix9058 = some suffix9084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r ([0, 4607814124505628838, 21, 79, 79, 79, 79, 4607365687246521030, 21, 79, 79, 21, 79, 79, 4607340057898447062, 4210873894752371622, 79, 79, 4436792257961234438, 4300945689974416310, 3931650589374948802, 959, 3769521217202472610, 4607418798141698366, 959, 4129809024233989282] ++ tail) = some tail from by
      intro tail
      rfl) suffix9084
  | decide +kernel

theorem ok_root_3_8_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l suffix9084 = some suffix9117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 959, 79, 79, 79, 959, 79, 79, 79, 959, 79, 959, 79, 959, 79, 959, 79, 959, 959, 959, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix9117
  | decide +kernel

theorem ok_root_3_8_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r suffix9117 = some suffix9150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r ([0, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 79, 39, 79, 79, 79, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix9150
  | decide +kernel

theorem ok_root_3_8_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l suffix9150 = some suffix9151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l ([4024037630155411462] ++ tail) = some tail from by
      intro tail
      rfl) suffix9151
  | decide +kernel

theorem ok_root_3_8_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r suffix9151 = some suffix9152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r ([4607848964978659766] ++ tail) = some tail from by
      intro tail
      rfl) suffix9152
  | decide +kernel

theorem ok_root_3_8_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l suffix9152 = some suffix9153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l ([3925204470429905262] ++ tail) = some tail from by
      intro tail
      rfl) suffix9153
  | decide +kernel

theorem ok_root_3_8_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r suffix9153 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r ([4607708484211348454] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_3_8_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l suffix9154 = some suffix9187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l ([0, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9187
  | decide +kernel

theorem ok_root_3_8_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r suffix9187 = some suffix9217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r ([0, 4363995471658468682, 3940657385648670466, 959, 3805549534081902562, 4607444568984748814, 959, 21, 4084772303543887706, 17, 959, 3625405523418229058, 17, 959, 3877606943696136170, 3994700804012582394, 3733492111566169930, 959, 3571362713690949682, 4418038954321298342, 959, 3850585744601220770, 959, 17, 959, 959, 17, 17, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9217
  | decide +kernel

theorem ok_root_3_8_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.l suffix9217 = some suffix9250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.l ([0, 959, 79, 959, 79, 959, 959, 959, 79, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 39, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9250
  | decide +kernel

theorem ok_root_3_8_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.r suffix9250 = some suffix9283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.r ([0, 79, 79, 39, 79, 79, 79, 79, 79, 959, 959, 79, 79, 959, 959, 79, 79, 39, 79, 39, 39, 959, 79, 79, 79, 959, 959, 39, 39, 959, 959, 959, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix9283
  | decide +kernel

theorem ok_root_3_8_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.l suffix9283 = some suffix9284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.l ([4608634511041130862] ++ tail) = some tail from by
      intro tail
      rfl) suffix9284
  | decide +kernel

theorem ok_root_3_8_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.r suffix9284 = some suffix9285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.r ([4282930394319840794] ++ tail) = some tail from by
      intro tail
      rfl) suffix9285
  | decide +kernel

theorem ok_root_3_8_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.l suffix9285 = some suffix9317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.l ([0, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9317
  | decide +kernel

theorem ok_root_3_8_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.r suffix9317 = some suffix9344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.r ([0, 959, 79, 79, 79, 959, 79, 959, 959, 959, 79, 959, 959, 959, 959, 959, 79, 79, 959, 959, 959, 959, 959, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9344
  | decide +kernel

theorem ok_root_3_8_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l suffix9344 = some suffix9370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l ([0, 3424744009753424038, 3959622155259343062, 959, 3180969950428509110, 5, 3563942679668584766, 959, 4418092656786092342, 959, 959, 3681378450926301190, 4292738642477944838, 959, 959, 5, 3333837448629875622, 5, 2748756396315416002, 3154018635509257046, 3459467922097321082, 959, 959, 5, 959, 3126759749391570082] ++ tail) = some tail from by
      intro tail
      rfl) suffix9370
  | decide +kernel

theorem ok_root_3_8_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r suffix9370 = some suffix9371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r ([3715478312587597530] ++ tail) = some tail from by
      intro tail
      rfl) suffix9371
  | decide +kernel

theorem ok_root_3_8_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l suffix9371 = some suffix9401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l ([0, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 2001941306723972866, 2298695406251661130, 959, 9, 9, 959, 959, 959, 959, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9401
  | decide +kernel

theorem ok_root_3_8_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r suffix9401 = some suffix9402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r ([2829192380625635658] ++ tail) = some tail from by
      intro tail
      rfl) suffix9402
  | decide +kernel

theorem ok_root_3_8_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l suffix9402 = some suffix9403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l ([3771204178148323766] ++ tail) = some tail from by
      intro tail
      rfl) suffix9403
  | decide +kernel

theorem ok_root_3_8_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r suffix9403 = some suffix9404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r ([4400025077991412590] ++ tail) = some tail from by
      intro tail
      rfl) suffix9404
  | decide +kernel

theorem ok_root_3_8_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l suffix9404 = some suffix9405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l ([2911280840719431194] ++ tail) = some tail from by
      intro tail
      rfl) suffix9405
  | decide +kernel

theorem ok_root_3_8_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r suffix9405 = some suffix9406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r ([3288550471646844778] ++ tail) = some tail from by
      intro tail
      rfl) suffix9406
  | decide +kernel

theorem ok_root_3_8_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l suffix9406 = some suffix9439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l ([0, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 1363, 3598543223832982930, 959, 959, 5, 4120907883707404958, 959, 959, 959, 1363, 959, 959, 1363, 1363, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix9439
  | decide +kernel

theorem ok_root_3_8_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r suffix9439 = some suffix9440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r ([3368700747023075658] ++ tail) = some tail from by
      intro tail
      rfl) suffix9440
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
