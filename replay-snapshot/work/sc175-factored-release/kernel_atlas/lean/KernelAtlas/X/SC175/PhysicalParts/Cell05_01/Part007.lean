import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_01.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_3_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.l T4_3.l T5_10.r suffix6654 = some suffix6663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.l T4_3.l T5_10.r ([0, 2918340297048390602, 3252011207992810442, 3617471971882702706, 3699235564600432578, 2918340120892103578, 3395739376666287174, 3869304175212894138, 3924248454443833306] ++ tail) = some tail from by
      intro tail
      rfl) suffix6663
  | decide +kernel

theorem ok_root_4_3_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_10.l suffix6663 = some suffix6670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_10.l ([0, 2278828827949279994, 2855528453515625462, 2377907865065630442, 2062655616473614946, 3026427332384875858, 2297283533974978566] ++ tail) = some tail from by
      intro tail
      rfl) suffix6670
  | decide +kernel

theorem ok_root_4_3_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_10.r suffix6670 = some suffix6903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.l T4_3.r T5_10.r ([0, 3392303708842869498, 3843063279631512706, 0, 175, 0, 9, 175, 3294120503053239434, 9, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 4607492571077509754, 0, 2675145440412581150, 2485994041390398798, 763, 175, 763, 175, 763, 763, 763, 763, 763, 763, 763, 2855289631594290414, 3062455300335607062, 2873304012915555526, 3080469681648491758, 0, 175, 175, 9, 3756549328188137854, 4067534776081216058, 3392386056252019346, 0, 2251806577425419670, 2350885709123063246, 175, 763, 3095689371846525846, 763, 2287835348674604390, 763, 763, 763, 763, 763, 3914975506207126166, 4189941004713833310, 4608177777371648582, 4608577728727385046, 4189918546330366750, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 21, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 3870574798111249810, 3934671408349392902, 3251606501978340282, 4338221387649049182, 4022303804048487546, 4131519762335274410, 1, 4276663418994290694] ++ tail) = some tail from by
      intro tail
      rfl) suffix6903
  | decide +kernel

theorem ok_root_4_3_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_10.l suffix6903 = some suffix6904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_10.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6904
  | decide +kernel

theorem ok_root_4_3_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_10.r suffix6904 = some suffix6911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.r T4_3.l T5_10.r ([0, 4349056668081008678, 4412388022276854326, 4106850989016829958, 4610221457099026446, 4610603528598262286, 4215042872716705798] ++ tail) = some tail from by
      intro tail
      rfl) suffix6911
  | decide +kernel

theorem ok_root_4_3_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_10.l suffix6911 = some suffix6914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_10.l ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6914
  | decide +kernel

theorem ok_root_4_3_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_10.r suffix6914 = some suffix7046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_5.r T2_1.r T3_4.r T4_3.r T5_10.r ([0, 3353988861261307910, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 1, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 3467304112408494086, 1, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 0, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 1, 3584494399328755718, 1, 3120605590559588358, 4079416009932058630, 1, 4232529575131541510, 3408510717792288774] ++ tail) = some tail from by
      intro tail
      rfl) suffix7046
  | decide +kernel

theorem ok_root_4_3_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_4.v).add T4_3.v).add T5_10.v) T1_5 T2_1 T3_4 T4_3 T5_10 suffix2353 = some suffix7046 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_1 T3_4 T4_3 T5_10 suffix2354 = some suffix7046
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6629)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3413)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2457)
            · exact ok_root_4_3_10_b0
            · exact ok_root_4_3_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_4_3_10_b2
            · exact ok_root_4_3_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3116)
            · exact ok_root_4_3_10_b4
            · exact ok_root_4_3_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
            · exact ok_root_4_3_10_b6
            · exact ok_root_4_3_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3698)
            · exact ok_root_4_3_10_b8
            · exact ok_root_4_3_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4573)
            · exact ok_root_4_3_10_b10
            · exact ok_root_4_3_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5593)
            · exact ok_root_4_3_10_b12
            · exact ok_root_4_3_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6114)
            · exact ok_root_4_3_10_b14
            · exact ok_root_4_3_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6630)
            · exact ok_root_4_3_10_b16
            · exact ok_root_4_3_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6636)
            · exact ok_root_4_3_10_b18
            · exact ok_root_4_3_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6649)
            · exact ok_root_4_3_10_b20
            · exact ok_root_4_3_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
            · exact ok_root_4_3_10_b22
            · exact ok_root_4_3_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6654)
            · exact ok_root_4_3_10_b24
            · exact ok_root_4_3_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6670)
            · exact ok_root_4_3_10_b26
            · exact ok_root_4_3_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
            · exact ok_root_4_3_10_b28
            · exact ok_root_4_3_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_4_3_10_b30
            · exact ok_root_4_3_10_b31

theorem ok_root_4_3_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_11.l suffix7047 = some suffix7115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_11.l ([0, 5, 5, 0, 439, 439, 439, 439, 439, 439, 439, 5, 5, 2659763861250382938, 5, 0, 1487, 5, 1487, 1487, 1487, 5, 5, 0, 439, 5, 439, 439, 439, 439, 439, 439, 439, 5, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 5, 439, 439, 3727707061358696730, 5, 5, 5, 0, 439, 439, 439, 5, 5, 439, 439, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7115
  | decide +kernel

theorem ok_root_4_3_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_11.r suffix7115 = some suffix7116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.l T4_3.l T5_11.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7116
  | decide +kernel

theorem ok_root_4_3_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_11.l suffix7116 = some suffix7225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_11.l ([0, 2162736013167157182, 0, 439, 439, 439, 439, 439, 439, 3427077076606261594, 1426915411544778818, 2207543010307915774, 3010216554379157382, 1559978309463543166, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 3467582603644189154, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 2291492190186416330, 2097619399811904818, 0, 5, 2846282003173965326, 5, 439, 5, 2792238747532795462, 5, 2370195346020216406, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 5, 5, 439, 5, 439, 439, 175, 439, 3953190207448160202, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 3445178954750879434] ++ tail) = some tail from by
      intro tail
      rfl) suffix7225
  | decide +kernel

theorem ok_root_4_3_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_11.r suffix7225 = some suffix7226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.l T4_3.r T5_11.r ([3810005708955940970] ++ tail) = some tail from by
      intro tail
      rfl) suffix7226
  | decide +kernel

theorem ok_root_4_3_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_11.l suffix7226 = some suffix7275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_11.l ([0, 5, 1697741016544581242, 5, 3265108218834354694, 4133687624122504410, 5, 0, 439, 439, 439, 439, 439, 5, 439, 439, 67, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 5, 439, 439, 439, 439, 439, 439, 439, 5, 439, 439, 2382291882626521678, 3954159313371378286, 3346172848608199246, 3530820184205263766, 5, 5, 4196746763790455702, 5, 4035224081263325430, 4152317379508564614] ++ tail) = some tail from by
      intro tail
      rfl) suffix7275
  | decide +kernel

theorem ok_root_4_3_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_11.r suffix7275 = some suffix7276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.r T4_3.l T5_11.r ([3872934782832744290] ++ tail) = some tail from by
      intro tail
      rfl) suffix7276
  | decide +kernel

theorem ok_root_4_3_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_11.l suffix7276 = some suffix7412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_11.l ([0, 0, 439, 439, 439, 439, 439, 3057941330972157170, 941249418295948362, 17, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 0, 439, 439, 439, 439, 17, 439, 439, 439, 439, 439, 439, 439, 439, 5, 439, 439, 439, 17, 439, 439, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 1513206106146678646, 2742689949146194494, 17, 2238286267235041870, 17, 1859813223478334142, 5, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 175, 439, 439, 439, 439, 439, 439, 439, 175, 439, 175, 439, 439, 439, 175, 439, 2575977256396527210, 0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 175, 439, 175, 439, 2031120312854807870, 3391208733573587142, 3584863242638770766, 2850776228831854774, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7412
  | decide +kernel

theorem ok_root_4_3_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_11.r suffix7412 = some suffix7419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.l T3_4.r T4_3.r T5_11.r ([0, 3382200168799921666, 17, 17, 5, 3427235963487200450, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7419
  | decide +kernel

theorem ok_root_4_3_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_11.l suffix7419 = some suffix7599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_11.l ([0, 3423807090664152070, 3537560635153850066, 3590988873158630734, 0, 5, 67, 5, 67, 5, 67, 1487, 67, 67, 3806890573520968170, 67, 67, 67, 5, 5, 67, 5, 5, 67, 5, 67, 67, 5, 4024751671987935386, 0, 67, 3581433223550344018, 67, 439, 67, 2993914604305784158, 67, 439, 67, 3698509135726254978, 67, 763, 67, 67, 67, 67, 3599430442056424034, 5, 439, 439, 67, 5, 67, 439, 67, 3743778640505084426, 67, 763, 67, 67, 67, 67, 4241438089257425242, 3698289001573129398, 3616554623646687230, 4050276307563454070, 0, 67, 67, 3905987323065539058, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 4511448122618026146, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 763, 67, 763, 67, 67, 67, 67, 67, 763, 67, 763, 67, 67, 67, 67, 4611014329360562522, 5, 3387672714910112782, 5, 3798859757293410354, 0, 5, 439, 5, 5, 5, 439, 439, 763, 5, 763, 763, 67, 5, 67, 763, 5, 5, 5, 5, 5, 763, 5, 5, 5, 175, 5, 3997650840952248362, 3617083488198466726, 4060094915109984306, 0, 763, 5, 763, 763, 67, 4195247335158060722, 67, 67, 763, 763, 763, 67, 67, 67, 67, 5, 763, 763, 4032818801912321802, 5, 763, 763, 763, 763, 763, 21, 763, 763, 4385171360117168162] ++ tail) = some tail from by
      intro tail
      rfl) suffix7599
  | decide +kernel

theorem ok_root_4_3_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_11.r suffix7599 = some suffix7600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.l T4_3.l T5_11.r ([4188036527449708834] ++ tail) = some tail from by
      intro tail
      rfl) suffix7600
  | decide +kernel

theorem ok_root_4_3_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.l suffix7601 = some suffix7626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.l ([0, 763, 763, 439, 763, 439, 439, 763, 763, 763, 763, 439, 763, 763, 763, 439, 763, 439, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7626
  | decide +kernel

theorem ok_root_4_3_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.r suffix7626 = some suffix7627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.r ([3019276529739751006] ++ tail) = some tail from by
      intro tail
      rfl) suffix7627
  | decide +kernel

theorem ok_root_4_3_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.l suffix7627 = some suffix7628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.l ([1830203082938887414] ++ tail) = some tail from by
      intro tail
      rfl) suffix7628
  | decide +kernel

theorem ok_root_4_3_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.r suffix7628 = some suffix7629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7629
  | decide +kernel

theorem ok_root_4_3_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.l suffix7629 = some suffix7662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.l ([0, 439, 439, 439, 439, 67, 439, 439, 439, 67, 439, 439, 439, 67, 67, 67, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 67, 439, 175, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix7662
  | decide +kernel

theorem ok_root_4_3_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.r suffix7662 = some suffix7686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.r ([0, 2316055392965406718, 439, 439, 3193048241471694818, 439, 2370344767144415038, 763, 439, 3157019366971664330, 439, 13, 3518434592132439422, 439, 439, 4611402182086932026, 439, 3129997829651433194, 763, 763, 439, 4611621835019523602, 439, 3093968946582390506] ++ tail) = some tail from by
      intro tail
      rfl) suffix7686
  | decide +kernel

theorem ok_root_4_3_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.l suffix7686 = some suffix7717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.l ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix7717
  | decide +kernel

theorem ok_root_4_3_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.r suffix7717 = some suffix7728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.r ([0, 439, 439, 439, 439, 439, 439, 763, 439, 13, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix7728
  | decide +kernel

theorem ok_root_4_3_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.l suffix7728 = some suffix7750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.l ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7750
  | decide +kernel

theorem ok_root_4_3_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.r suffix7750 = some suffix7751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.r ([3091457268673613142] ++ tail) = some tail from by
      intro tail
      rfl) suffix7751
  | decide +kernel

theorem ok_root_4_3_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.l suffix7751 = some suffix7752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.l ([2109496628303318118] ++ tail) = some tail from by
      intro tail
      rfl) suffix7752
  | decide +kernel

theorem ok_root_4_3_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.r suffix7752 = some suffix7752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7752
  | decide +kernel

theorem ok_root_4_3_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.l suffix7752 = some suffix7785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.l ([0, 67, 763, 439, 763, 67, 67, 67, 67, 67, 763, 763, 763, 67, 67, 67, 67, 67, 763, 439, 763, 67, 67, 67, 439, 67, 763, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7785
  | decide +kernel

theorem ok_root_4_3_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.r suffix7785 = some suffix7786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.r ([3566257174363228506] ++ tail) = some tail from by
      intro tail
      rfl) suffix7786
  | decide +kernel

theorem ok_root_4_3_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.l suffix7786 = some suffix7811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.l ([0, 439, 763, 439, 439, 439, 439, 763, 763, 763, 763, 439, 763, 763, 439, 439, 439, 439, 763, 763, 763, 439, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7811
  | decide +kernel

theorem ok_root_4_3_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.r suffix7811 = some suffix7812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.r ([2615601829323024586] ++ tail) = some tail from by
      intro tail
      rfl) suffix7812
  | decide +kernel

theorem ok_root_4_3_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.l suffix7812 = some suffix7835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.l ([0, 763, 763, 763, 3080469123692641846, 763, 2540036387035160390, 763, 763, 763, 763, 763, 763, 3170541562698415502, 5, 2774224280295554606, 3062454639300574854, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7835
  | decide +kernel

theorem ok_root_4_3_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.r suffix7835 = some suffix7836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.l T5_11.l.r ([3708240475468078318] ++ tail) = some tail from by
      intro tail
      rfl) suffix7836
  | decide +kernel

theorem ok_root_4_3_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.l suffix7836 = some suffix7847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.l ([0, 763, 1819732030609100798, 763, 763, 763, 763, 2242798734336429854, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7847
  | decide +kernel

theorem ok_root_4_3_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.r suffix7847 = some suffix7848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.l T4_3.r.r T5_11.l.r ([2992756309030767594] ++ tail) = some tail from by
      intro tail
      rfl) suffix7848
  | decide +kernel

theorem ok_root_4_3_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.l suffix7848 = some suffix7881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.l ([0, 439, 439, 439, 439, 175, 439, 175, 439, 439, 763, 175, 439, 175, 439, 175, 439, 3518348056602876570, 5, 175, 3371846848015767282, 175, 439, 175, 439, 175, 763, 175, 763, 175, 763, 175, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix7881
  | decide +kernel

theorem ok_root_4_3_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.r suffix7881 = some suffix7882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.l T5_11.l.r ([4439886400602511330] ++ tail) = some tail from by
      intro tail
      rfl) suffix7882
  | decide +kernel

theorem ok_root_4_3_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.l suffix7882 = some suffix7915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.l ([0, 439, 439, 439, 439, 175, 439, 439, 439, 439, 439, 439, 439, 175, 439, 175, 439, 439, 3527506676166958718, 2353813447400289482, 2480234950764271022, 175, 439, 175, 439, 175, 763, 763, 763, 175, 439, 175, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix7915
  | decide +kernel

theorem ok_root_4_3_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.r suffix7915 = some suffix7916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.l T3_4.l.r T4_3.r.r T5_11.l.r ([3399870279308740394] ++ tail) = some tail from by
      intro tail
      rfl) suffix7916
  | decide +kernel

theorem ok_root_4_3_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.l suffix7916 = some suffix7940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.l ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7940
  | decide +kernel

theorem ok_root_4_3_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.r suffix7940 = some suffix7941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.l T5_11.l.r ([4167492665463545366] ++ tail) = some tail from by
      intro tail
      rfl) suffix7941
  | decide +kernel

theorem ok_root_4_3_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.l suffix7941 = some suffix7960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.l ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7960
  | decide +kernel

theorem ok_root_4_3_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.r suffix7960 = some suffix7961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.l T4_3.r.r T5_11.l.r ([3028785105781631874] ++ tail) = some tail from by
      intro tail
      rfl) suffix7961
  | decide +kernel

theorem ok_root_4_3_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.l suffix7961 = some suffix7994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.l ([0, 763, 763, 763, 763, 67, 763, 175, 439, 763, 763, 763, 763, 67, 67, 67, 763, 763, 763, 175, 763, 175, 763, 175, 763, 763, 763, 763, 763, 175, 763, 175, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7994
  | decide +kernel

theorem ok_root_4_3_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.r suffix7994 = some suffix7995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.l T5_11.l.r ([4611137221675153370] ++ tail) = some tail from by
      intro tail
      rfl) suffix7995
  | decide +kernel

theorem ok_root_4_3_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.l suffix7995 = some suffix8028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.l ([0, 763, 763, 763, 763, 175, 439, 175, 439, 763, 763, 763, 763, 175, 763, 763, 763, 175, 763, 763, 763, 175, 439, 175, 439, 763, 763, 763, 763, 175, 763, 175, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix8028
  | decide +kernel

theorem ok_root_4_3_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.r suffix8028 = some suffix8029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_1.r.r T3_4.l.r T4_3.r.r T5_11.l.r ([3444127822066575746] ++ tail) = some tail from by
      intro tail
      rfl) suffix8029
  | decide +kernel

theorem ok_root_4_3_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.l T4_3.r T5_11.l suffix7600 = some suffix8029 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_4.l T4_3.r T5_11.l suffix7601 = some suffix8029
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7728)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
            · exact ok_root_4_3_11_b10_b0
            · exact ok_root_4_3_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
            · exact ok_root_4_3_11_b10_b2
            · exact ok_root_4_3_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7662)
            · exact ok_root_4_3_11_b10_b4
            · exact ok_root_4_3_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7717)
            · exact ok_root_4_3_11_b10_b6
            · exact ok_root_4_3_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
            · exact ok_root_4_3_11_b10_b8
            · exact ok_root_4_3_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
            · exact ok_root_4_3_11_b10_b10
            · exact ok_root_4_3_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7785)
            · exact ok_root_4_3_11_b10_b12
            · exact ok_root_4_3_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7811)
            · exact ok_root_4_3_11_b10_b14
            · exact ok_root_4_3_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7916)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
            · exact ok_root_4_3_11_b10_b16
            · exact ok_root_4_3_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
            · exact ok_root_4_3_11_b10_b18
            · exact ok_root_4_3_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7881)
            · exact ok_root_4_3_11_b10_b20
            · exact ok_root_4_3_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7915)
            · exact ok_root_4_3_11_b10_b22
            · exact ok_root_4_3_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7940)
            · exact ok_root_4_3_11_b10_b24
            · exact ok_root_4_3_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
            · exact ok_root_4_3_11_b10_b26
            · exact ok_root_4_3_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_4_3_11_b10_b28
            · exact ok_root_4_3_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8028)
            · exact ok_root_4_3_11_b10_b30
            · exact ok_root_4_3_11_b10_b31

theorem ok_root_4_3_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.l T4_3.r T5_11.r suffix8029 = some suffix8036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.l T4_3.r T5_11.r ([0, 3818951334754830650, 13, 4530397995652356050, 3656768971871807354, 4611594446466152394, 3611609830052890522] ++ tail) = some tail from by
      intro tail
      rfl) suffix8036
  | decide +kernel

theorem ok_root_4_3_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_11.l suffix8036 = some suffix8162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.l.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_11.l ([0, 4611473744026809410, 4611658058219779386, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 4610990504706929398, 67, 439, 67, 1487, 67, 439, 67, 67, 67, 67, 67, 67, 67, 67, 3120903832872164474, 3881951927878312734, 3936012492254381098, 3463266283990893214, 3602877640502551510, 4304982292155962618, 4260095520225990074, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 4016539194863656442, 3719584614853493766, 9, 3512717781330068278, 3602780771625862210, 4349455876235465962, 5, 4611394553923080942, 4611543632204338250, 4557562751828341206, 4062245515508744534, 4134302834668589766, 4610893318178641042, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 5, 67, 4610761883690021678, 67, 4611175394174120390, 67, 67, 67, 4592496873914242014, 67, 67, 67, 67, 67, 67, 4611605015499912290, 4224049766676316918, 4035170969153135078, 4071208313156870966] ++ tail) = some tail from by
      intro tail
      rfl) suffix8162
  | decide +kernel

theorem ok_root_4_3_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_11.r suffix8162 = some suffix8163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_11.r.v) T1_5.l T2_1.r T3_4.r T4_3.l T5_11.r ([4179337637234669338] ++ tail) = some tail from by
      intro tail
      rfl) suffix8163
  | decide +kernel

theorem ok_root_4_3_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.l suffix8164 = some suffix8197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.l ([0, 67, 439, 439, 439, 67, 439, 439, 439, 67, 67, 67, 67, 67, 67, 67, 67, 67, 439, 175, 439, 67, 439, 439, 439, 67, 67, 67, 439, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8197
  | decide +kernel

theorem ok_root_4_3_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.r suffix8197 = some suffix8230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.l T5_11.l.r ([0, 439, 2922833418660275354, 439, 439, 439, 17, 439, 439, 439, 2931840557684933818, 439, 439, 439, 2868790540682830782, 439, 439, 439, 3674935234817033094, 439, 439, 439, 439, 439, 439, 439, 3611884736862561206, 439, 439, 439, 3328158114873549558, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix8230
  | decide +kernel

theorem ok_root_4_3_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.l suffix8230 = some suffix8263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.l ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 175, 439, 439, 439, 175, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix8263
  | decide +kernel

theorem ok_root_4_3_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.r suffix8263 = some suffix8287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.l.v).add T4_3.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.l T4_3.r.r T5_11.l.r ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix8287
  | decide +kernel

theorem ok_root_4_3_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.l suffix8287 = some suffix8288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.l ([2913826614442132110] ++ tail) = some tail from by
      intro tail
      rfl) suffix8288
  | decide +kernel

theorem ok_root_4_3_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.r suffix8288 = some suffix8289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_4.r.r.v).add T4_3.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_1.r.l T3_4.r.r T4_3.r.l T5_11.l.r ([3111984757494473670] ++ tail) = some tail from by
      intro tail
      rfl) suffix8289
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_01
