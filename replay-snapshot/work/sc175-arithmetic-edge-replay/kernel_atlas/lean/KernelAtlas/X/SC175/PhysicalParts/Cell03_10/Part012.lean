import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_10.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_2_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_2.l suffix13439 = some suffix13439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13439
  | decide +kernel

theorem ok_root_9_2_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_2.r suffix13439 = some suffix13442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.l T4_2.r T5_2.r ([0, 4043559571158628378, 3710935313398613266] ++ tail) = some tail from by
      intro tail
      rfl) suffix13442
  | decide +kernel

theorem ok_root_9_2_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_2.l suffix13442 = some suffix13443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_2.l ([729332457252346610] ++ tail) = some tail from by
      intro tail
      rfl) suffix13443
  | decide +kernel

theorem ok_root_9_2_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_2.r suffix13443 = some suffix13612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_2.l T5_2.r ([0, 990787946361974134, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 2643063231661910786, 0, 491, 491, 635, 491, 491, 491, 491, 491, 635, 491, 635, 635, 635, 491, 635, 635, 491, 635, 491, 491, 491, 378060482284269062, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 918294527357406162, 1044832012916887286, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 2715666423531339190, 179885609813078014, 2282959979441966486, 8441570486508202, 0, 491, 491, 635, 491, 491, 491, 635, 491, 491, 491, 635, 491, 491, 491, 491, 491, 635, 635, 635, 635, 21, 491, 21, 635, 635, 491, 635, 635, 491, 635, 491, 1418629773892569626, 0, 635, 491, 635, 635, 635, 491, 635, 635, 491, 635, 635, 491, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 21, 8005727543462498, 873166171240499418, 0, 635, 491, 635, 491, 491, 491, 491, 635, 635, 491, 1193451090248837258, 21, 495392296941210774] ++ tail) = some tail from by
      intro tail
      rfl) suffix13612
  | decide +kernel

theorem ok_root_9_2_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_2.l suffix13612 = some suffix13612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13612
  | decide +kernel

theorem ok_root_9_2_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_2.r suffix13612 = some suffix13616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_2.r T5_2.r ([0, 3538769384909719762, 3057297641111766770, 2642570651367376898] ++ tail) = some tail from by
      intro tail
      rfl) suffix13616
  | decide +kernel

theorem ok_root_9_2_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_2.v).add T5_2.v) T1_3 T2_10 T3_9 T4_2 T5_2 suffix11887 = some suffix13616 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_9 T4_2 T5_2 suffix11888 = some suffix13616
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11900)
            · exact ok_root_9_2_2_b0
            · exact ok_root_9_2_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12171)
            · exact ok_root_9_2_2_b2
            · exact ok_root_9_2_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12174)
            · exact ok_root_9_2_2_b4
            · exact ok_root_9_2_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
            · exact ok_root_9_2_2_b6
            · exact ok_root_9_2_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12247)
            · exact ok_root_9_2_2_b8
            · exact ok_root_9_2_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
            · exact ok_root_9_2_2_b10
            · exact ok_root_9_2_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12401)
            · exact ok_root_9_2_2_b12
            · exact ok_root_9_2_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12435)
            · exact ok_root_9_2_2_b14
            · exact ok_root_9_2_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13106)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12473)
            · exact ok_root_9_2_2_b16
            · exact ok_root_9_2_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12937)
            · exact ok_root_9_2_2_b18
            · exact ok_root_9_2_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12943)
            · exact ok_root_9_2_2_b20
            · exact ok_root_9_2_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13105)
            · exact ok_root_9_2_2_b22
            · exact ok_root_9_2_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13442)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13111)
            · exact ok_root_9_2_2_b24
            · exact ok_root_9_2_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13439)
            · exact ok_root_9_2_2_b26
            · exact ok_root_9_2_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13443)
            · exact ok_root_9_2_2_b28
            · exact ok_root_9_2_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13612)
            · exact ok_root_9_2_2_b30
            · exact ok_root_9_2_2_b31

theorem ok_root_9_2_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_3.l suffix13617 = some suffix13698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_3.l ([0, 4572474199667225558, 4302187496798725522, 4608978036778415786, 4608297027158291690, 4608810357279029234, 4419031141487793746, 4077122727928496278, 4609206490821214398, 3761764831529247446, 4374922106531816150, 0, 635, 1039, 635, 491, 4319978380915229478, 635, 4608555833298342838, 91, 1039, 635, 1039, 91, 491, 635, 4608872406420329794, 635, 1039, 635, 1039, 491, 3896526061870588358, 635, 4347197839232942646, 91, 1039, 635, 1039, 491, 491, 635, 635, 4193939928503947662, 4609637541841679310, 0, 491, 491, 491, 9, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 3860576464048022414, 4609540140867015962, 4482762967192548214] ++ tail) = some tail from by
      intro tail
      rfl) suffix13698
  | decide +kernel

theorem ok_root_9_2_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_3.r suffix13698 = some suffix13699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_2.l T5_3.r ([4004674944700461654] ++ tail) = some tail from by
      intro tail
      rfl) suffix13699
  | decide +kernel

theorem ok_root_9_2_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_3.l suffix13699 = some suffix13700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_3.l ([4421413624271327918] ++ tail) = some tail from by
      intro tail
      rfl) suffix13700
  | decide +kernel

theorem ok_root_9_2_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_3.r suffix13700 = some suffix13700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_2.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13700
  | decide +kernel

theorem ok_root_9_2_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_3.l suffix13700 = some suffix13736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_3.l ([0, 4383506801262704954, 3464438998839977154, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 3545236237144270162, 4249137460699551426, 9, 1712996162104572454, 9, 3753635948396759050] ++ tail) = some tail from by
      intro tail
      rfl) suffix13736
  | decide +kernel

theorem ok_root_9_2_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_3.r suffix13736 = some suffix13737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_2.l T5_3.r ([3306308434828031706] ++ tail) = some tail from by
      intro tail
      rfl) suffix13737
  | decide +kernel

theorem ok_root_9_2_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_3.l suffix13737 = some suffix13738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_3.l ([3326418506141288330] ++ tail) = some tail from by
      intro tail
      rfl) suffix13738
  | decide +kernel

theorem ok_root_9_2_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_3.r suffix13738 = some suffix13738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_2.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13738
  | decide +kernel

theorem ok_root_9_2_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_3.l suffix13738 = some suffix13881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_3.l ([0, 3978993435490130258, 5, 3987929853910325810, 4050356284849920154, 5, 5, 0, 91, 91, 635, 1039, 91, 91, 635, 5, 91, 91, 91, 91, 91, 91, 91, 635, 1039, 91, 91, 491, 635, 91, 91, 91, 1039, 91, 91, 91, 635, 3163852258811057098, 4240729696049829730, 5, 0, 91, 491, 491, 491, 491, 491, 491, 491, 91, 91, 491, 491, 491, 491, 491, 491, 91, 491, 491, 491, 491, 491, 491, 491, 91, 91, 491, 491, 491, 491, 491, 491, 0, 491, 491, 491, 491, 491, 491, 5, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 5, 491, 491, 491, 491, 4276740329916340330, 4312066140042958442, 0, 91, 91, 91, 91, 91, 91, 91, 5, 5, 0, 91, 91, 491, 491, 491, 491, 91, 91, 91, 491, 91, 491, 491, 491, 91, 91, 491, 491, 491, 0, 491, 491, 5, 491, 491, 491, 491, 491, 491, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix13881
  | decide +kernel

theorem ok_root_9_2_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_3.r suffix13881 = some suffix13884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_2.l T5_3.r ([0, 4013488355030676602, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix13884
  | decide +kernel

theorem ok_root_9_2_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_3.l suffix13884 = some suffix13885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_3.l ([3353723283374610458] ++ tail) = some tail from by
      intro tail
      rfl) suffix13885
  | decide +kernel

theorem ok_root_9_2_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_3.r suffix13885 = some suffix13885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_2.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13885
  | decide +kernel

theorem ok_root_9_2_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_3.l suffix13885 = some suffix13999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_3.l ([0, 3996822227512204082, 4041190421148211594, 3996654586726194238, 3555892186853678102, 5, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 4312742008872524186, 4329956882459400074, 1281068210431389090, 1748999154959444534, 3763091748034296362, 4221729255966505154, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 3700525936354007930, 5, 1070014985629302782, 3100237432285567866, 3682528529037139070, 3726835248860764810] ++ tail) = some tail from by
      intro tail
      rfl) suffix13999
  | decide +kernel

theorem ok_root_9_2_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_3.r suffix13999 = some suffix14004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_2.l T5_3.r ([0, 3689140954642028042, 9, 3527596376416327778, 3369737095709989242] ++ tail) = some tail from by
      intro tail
      rfl) suffix14004
  | decide +kernel

theorem ok_root_9_2_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_3.l suffix14004 = some suffix14005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_3.l ([3380813992116099538] ++ tail) = some tail from by
      intro tail
      rfl) suffix14005
  | decide +kernel

theorem ok_root_9_2_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_3.r suffix14005 = some suffix14006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.r T4_2.r T5_3.r ([3236031687976556714] ++ tail) = some tail from by
      intro tail
      rfl) suffix14006
  | decide +kernel

theorem ok_root_9_2_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_3.l suffix14006 = some suffix14171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_3.l ([0, 3127206811923709958, 3681597608505032710, 3018785852016312326, 3081506934367838214, 3798523510903554054, 0, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 491, 491, 635, 635, 635, 1039, 635, 635, 1039, 635, 1039, 635, 1039, 635, 1039, 635, 635, 635, 635, 3244037034957717510, 4150385197219840006, 3834526971515551750, 0, 491, 491, 491, 635, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 2702897011726344198, 635, 3378691501489045518, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 3090540668131442750, 0, 635, 4311344783685919190, 635, 9, 635, 635, 635, 491, 491, 635, 635, 3905915633473953926, 635, 3824824348823044382, 635, 635, 635, 635, 491, 491, 635, 635, 3924378675676889110, 1, 2226522259725443078, 2956509409752662022, 0, 1039, 635, 1039, 1039, 635, 635, 1039, 635, 1039, 1039, 1039, 1, 3092048698790780934, 0, 635, 2135566895761309702, 635, 1, 1577085417809104902, 1955273437332230150, 635, 2685111096853561350, 635, 1757317556922871814, 635, 635, 491, 491, 491, 491, 1307124736974131206, 1, 960189364942123014, 1459992063544561670, 1946754051738849286, 1, 384014880388149254, 1180962623797596166, 635, 1, 185882824841097534, 825037661859983366, 635, 1802573176366043142, 2181293247646343174, 0, 635, 635, 3342878011130372102, 635, 635, 635, 635, 635, 635, 635, 2784678050785787910, 635, 635, 2667514366549131270, 635, 2956360340044218374] ++ tail) = some tail from by
      intro tail
      rfl) suffix14171
  | decide +kernel

theorem ok_root_9_2_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_3.r suffix14171 = some suffix14172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_2.l T5_3.r ([2875384039980646406] ++ tail) = some tail from by
      intro tail
      rfl) suffix14172
  | decide +kernel

theorem ok_root_9_2_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_3.l suffix14172 = some suffix14173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_3.l ([3182762290845687814] ++ tail) = some tail from by
      intro tail
      rfl) suffix14173
  | decide +kernel

theorem ok_root_9_2_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_3.r suffix14173 = some suffix14173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.l T4_2.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14173
  | decide +kernel

theorem ok_root_9_2_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_3.l suffix14173 = some suffix14319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_3.l ([0, 2676353632926573094, 3555205564908855806, 9, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 2694100472152818318, 0, 491, 491, 491, 491, 491, 635, 491, 491, 491, 491, 635, 9, 9, 9, 491, 491, 635, 635, 491, 491, 635, 491, 3590997593265103438, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 9, 3208718046195467666, 9, 1757813458469244934, 2803219459029630982, 1271222174001697254, 0, 491, 491, 2396915673305342006, 2558860756677058566, 491, 491, 2180690080273776870, 491, 491, 491, 491, 491, 491, 491, 491, 491, 563705609522769926, 1180610668743208966, 1667385782399504390, 1982505892229279750, 374563186814218518, 1333952335914291206, 1748160433605619718, 14754783483130430, 491, 825384527898374150, 1505194940906688518, 491, 491, 401945059462738070, 491, 1649481472617238534, 0, 3298026286183899350, 9, 3978385918034493782, 9, 9, 491, 491, 635, 3969308586258628942, 491, 491, 4095778051522634406, 9, 2631441254275899398, 2433177266141708342, 635, 2496263205881102342, 3510214043021508638, 3361226360535334918, 1956006829053079582, 2279954067313557510, 3271470413198426358, 3208051102199357582, 2757990584364212230, 457064200526317050, 1140359038797804022, 2010858015303803566, 2388519175450100102] ++ tail) = some tail from by
      intro tail
      rfl) suffix14319
  | decide +kernel

theorem ok_root_9_2_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_3.r suffix14319 = some suffix14320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_2.l T5_3.r ([2334230642799247638] ++ tail) = some tail from by
      intro tail
      rfl) suffix14320
  | decide +kernel

theorem ok_root_9_2_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_3.l suffix14320 = some suffix14321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.l.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_3.l ([2966684690299355678] ++ tail) = some tail from by
      intro tail
      rfl) suffix14321
  | decide +kernel

theorem ok_root_9_2_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_3.r suffix14321 = some suffix14321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_3.r.v) T1_3.r T2_10.l T3_9.r T4_2.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14321
  | decide +kernel

theorem ok_root_9_2_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.l suffix14322 = some suffix14355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.l ([0, 91, 1039, 635, 635, 91, 491, 635, 635, 91, 91, 635, 1039, 91, 91, 635, 635, 635, 1039, 635, 1039, 635, 635, 635, 635, 635, 1039, 635, 1039, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix14355
  | decide +kernel

theorem ok_root_9_2_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.r suffix14355 = some suffix14356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.r ([2493296379410149382] ++ tail) = some tail from by
      intro tail
      rfl) suffix14356
  | decide +kernel

theorem ok_root_9_2_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.l suffix14356 = some suffix14357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.l ([3107481761492300162] ++ tail) = some tail from by
      intro tail
      rfl) suffix14357
  | decide +kernel

theorem ok_root_9_2_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.r suffix14357 = some suffix14358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.r ([4591492417680740358] ++ tail) = some tail from by
      intro tail
      rfl) suffix14358
  | decide +kernel

theorem ok_root_9_2_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.l suffix14358 = some suffix14391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.l ([0, 491, 491, 491, 491, 491, 491, 491, 491, 91, 91, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14391
  | decide +kernel

theorem ok_root_9_2_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.r suffix14391 = some suffix14424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.r ([0, 491, 491, 491, 3941588643991601606, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 2756764654794825734, 491, 3405546368622534718, 491, 491, 491, 491, 491, 491, 491, 3518233150689444014, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14424
  | decide +kernel

theorem ok_root_9_2_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.l suffix14424 = some suffix14454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.l ([0, 491, 491, 635, 491, 491, 635, 491, 491, 491, 491, 491, 491, 491, 635, 635, 635, 635, 491, 491, 635, 635, 635, 491, 635, 635, 491, 491, 635, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14454
  | decide +kernel

theorem ok_root_9_2_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.r suffix14454 = some suffix14455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.r ([2709937936421507498] ++ tail) = some tail from by
      intro tail
      rfl) suffix14455
  | decide +kernel

theorem ok_root_9_2_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.l suffix14455 = some suffix14479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.l ([0, 91, 91, 635, 1039, 91, 91, 91, 635, 91, 91, 91, 635, 1039, 1039, 635, 91, 1039, 635, 635, 1246905877359390214, 1220273010485761462, 635, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix14479
  | decide +kernel

theorem ok_root_9_2_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.r suffix14479 = some suffix14487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.r ([0, 5, 2007228392906167478, 5, 5, 1611162765135975230, 1039, 1659642431253935706] ++ tail) = some tail from by
      intro tail
      rfl) suffix14487
  | decide +kernel

theorem ok_root_9_2_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.l suffix14487 = some suffix14488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.l ([2567049994469250326] ++ tail) = some tail from by
      intro tail
      rfl) suffix14488
  | decide +kernel

theorem ok_root_9_2_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.r suffix14488 = some suffix14489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.r ([3826267619619509746] ++ tail) = some tail from by
      intro tail
      rfl) suffix14489
  | decide +kernel

theorem ok_root_9_2_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.l suffix14489 = some suffix14522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.l ([0, 91, 91, 491, 491, 491, 491, 491, 491, 91, 91, 635, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 635, 491, 635, 635, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14522
  | decide +kernel

theorem ok_root_9_2_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.r suffix14522 = some suffix14553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.r ([0, 491, 491, 491, 5, 491, 491, 491, 491, 491, 5, 5, 491, 491, 491, 491, 491, 2513535721996738590, 491, 3761585911780847974, 491, 491, 491, 491, 1080041306782176694, 2180498683375976854, 5, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14553
  | decide +kernel

theorem ok_root_9_2_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.l suffix14553 = some suffix14567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.l ([0, 635, 491, 491, 491, 491, 635, 635, 491, 491, 635, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14567
  | decide +kernel

theorem ok_root_9_2_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.r suffix14567 = some suffix14568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.l T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.r ([2336587999023731922] ++ tail) = some tail from by
      intro tail
      rfl) suffix14568
  | decide +kernel

theorem ok_root_9_2_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.l suffix14568 = some suffix14593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.l ([0, 635, 1039, 635, 1039, 635, 1039, 635, 635, 1039, 1039, 635, 635, 1039, 635, 635, 1039, 1039, 1039, 635, 1039, 1039, 1039, 635, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix14593
  | decide +kernel

theorem ok_root_9_2_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.r suffix14593 = some suffix14594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.l T5_3.l.r ([1849448865121570822] ++ tail) = some tail from by
      intro tail
      rfl) suffix14594
  | decide +kernel

theorem ok_root_9_2_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.l suffix14594 = some suffix14601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.l ([0, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix14601
  | decide +kernel

theorem ok_root_9_2_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.r suffix14601 = some suffix14602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.l T4_2.l.r T5_3.l.r ([3181971664633757702] ++ tail) = some tail from by
      intro tail
      rfl) suffix14602
  | decide +kernel

theorem ok_root_9_2_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.l suffix14602 = some suffix14635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.l ([0, 491, 491, 635, 635, 491, 491, 491, 491, 491, 491, 635, 491, 491, 491, 491, 491, 635, 248836814821888006, 635, 1523636138469937158, 635, 491, 635, 635, 635, 6310773885957038, 635, 635, 491, 491, 635, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14635
  | decide +kernel

theorem ok_root_9_2_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.r suffix14635 = some suffix14657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.l T5_3.l.r ([0, 1730225805154357254, 2622175403290607622, 491, 491, 491, 491, 491, 1766175600561512454, 1408843387931045894, 491, 491, 491, 491, 1113356050363805702, 1, 761943501309661190, 1712431072730509318, 221740664998473734, 1442466062627082246, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix14657
  | decide +kernel

theorem ok_root_9_2_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.l suffix14657 = some suffix14686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.l ([0, 635, 635, 635, 635, 491, 491, 635, 635, 635, 635, 635, 635, 491, 491, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix14686
  | decide +kernel

theorem ok_root_9_2_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.r suffix14686 = some suffix14687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.l T3_9.l.r T4_2.l.r T5_3.l.r ([1998673239786520582] ++ tail) = some tail from by
      intro tail
      rfl) suffix14687
  | decide +kernel

theorem ok_root_9_2_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.l suffix14687 = some suffix14694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.l ([0, 1039, 635, 1039, 635, 1039, 7471349827287338] ++ tail) = some tail from by
      intro tail
      rfl) suffix14694
  | decide +kernel

theorem ok_root_9_2_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.r suffix14694 = some suffix14695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.l T5_3.l.r ([1614923094900162710] ++ tail) = some tail from by
      intro tail
      rfl) suffix14695
  | decide +kernel

theorem ok_root_9_2_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.l suffix14695 = some suffix14696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.l ([3030920643714995474] ++ tail) = some tail from by
      intro tail
      rfl) suffix14696
  | decide +kernel

theorem ok_root_9_2_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.r suffix14696 = some suffix14697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.l T4_2.l.r T5_3.l.r ([3547572990172860422] ++ tail) = some tail from by
      intro tail
      rfl) suffix14697
  | decide +kernel

theorem ok_root_9_2_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.l suffix14697 = some suffix14726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.l ([0, 635, 491, 635, 635, 491, 491, 491, 491, 89226270544129238, 477381429412955510, 635, 1148416988046415178, 491, 491, 491, 491, 7392099224942930, 6864652138288834, 635, 932244493821805182, 635, 491, 635, 491, 21, 7233804107372842, 635, 644013739637429578] ++ tail) = some tail from by
      intro tail
      rfl) suffix14726
  | decide +kernel

theorem ok_root_9_2_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.r suffix14726 = some suffix14746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.l T5_3.l.r ([0, 940231973858415362, 1189750565063634950, 1058244756250849478, 491, 491, 491, 491, 859435461025211546, 782196967615227274, 491, 491, 491, 491, 6205401225343862, 909467638446141602, 491, 491, 6759124909176562, 414330880636044122] ++ tail) = some tail from by
      intro tail
      rfl) suffix14746
  | decide +kernel

theorem ok_root_9_2_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.l suffix14746 = some suffix14759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.l ([0, 635, 635, 491, 491, 635, 635, 635, 491, 635, 635, 635, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix14759
  | decide +kernel

theorem ok_root_9_2_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.r suffix14759 = some suffix14765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_2.l.r T5_3.l.r ([0, 1706863385729134926, 491, 491, 491, 1053841336736330090] ++ tail) = some tail from by
      intro tail
      rfl) suffix14765
  | decide +kernel

theorem ok_root_9_2_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_3.l.v) T1_3.r T2_10.r T3_9.l T4_2.l T5_3.l suffix14321 = some suffix14765 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.l T4_2.l T5_3.l suffix14322 = some suffix14765
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14568)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14455)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14358)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14355)
            · exact ok_root_9_2_3_b24_b0
            · exact ok_root_9_2_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14357)
            · exact ok_root_9_2_3_b24_b2
            · exact ok_root_9_2_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14391)
            · exact ok_root_9_2_3_b24_b4
            · exact ok_root_9_2_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14454)
            · exact ok_root_9_2_3_b24_b6
            · exact ok_root_9_2_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14479)
            · exact ok_root_9_2_3_b24_b8
            · exact ok_root_9_2_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14488)
            · exact ok_root_9_2_3_b24_b10
            · exact ok_root_9_2_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14522)
            · exact ok_root_9_2_3_b24_b12
            · exact ok_root_9_2_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14567)
            · exact ok_root_9_2_3_b24_b14
            · exact ok_root_9_2_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14593)
            · exact ok_root_9_2_3_b24_b16
            · exact ok_root_9_2_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14601)
            · exact ok_root_9_2_3_b24_b18
            · exact ok_root_9_2_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14635)
            · exact ok_root_9_2_3_b24_b20
            · exact ok_root_9_2_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14686)
            · exact ok_root_9_2_3_b24_b22
            · exact ok_root_9_2_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14694)
            · exact ok_root_9_2_3_b24_b24
            · exact ok_root_9_2_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14696)
            · exact ok_root_9_2_3_b24_b26
            · exact ok_root_9_2_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14726)
            · exact ok_root_9_2_3_b24_b28
            · exact ok_root_9_2_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14759)
            · exact ok_root_9_2_3_b24_b30
            · exact ok_root_9_2_3_b24_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
