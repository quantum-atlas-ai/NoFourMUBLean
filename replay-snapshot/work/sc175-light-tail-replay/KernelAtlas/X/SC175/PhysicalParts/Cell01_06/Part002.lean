import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix2999 = some suffix3032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l ([0, 119, 531, 539, 539, 119, 119, 119, 119, 531, 171, 539, 539, 119, 119, 119, 539, 119, 539, 539, 539, 119, 119, 119, 119, 539, 171, 539, 539, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix3032
  | decide +kernel

theorem ok_root_2_5_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix3032 = some suffix3065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r ([0, 539, 178939554063972514, 395803391298631282, 323481695795803922, 531, 278018694276184250, 512905734644561546, 431585636005181218, 171, 171, 539, 512844145140692386, 171, 171, 1123, 620930497450603970, 539, 7266241261435482, 539, 21, 119, 7257324909402770, 71016285411997874, 70870961183783130, 171, 171, 539, 539, 171, 171, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3065
  | decide +kernel

theorem ok_root_2_5_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix3065 = some suffix3098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 539, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3098
  | decide +kernel

theorem ok_root_2_5_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix3098 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_2_5_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix3129 = some suffix3162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l ([0, 539, 171, 539, 539, 171, 171, 539, 539, 539, 171, 539, 539, 171, 171, 539, 171, 539, 539, 539, 539, 539, 171, 539, 539, 539, 171, 539, 539, 171, 171, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3162
  | decide +kernel

theorem ok_root_2_5_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix3162 = some suffix3194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r ([0, 171, 171, 539, 630501089032000046, 171, 171, 171, 171, 171, 171, 539, 409386550042132486, 171, 171, 171, 171, 171, 171, 539, 539, 171, 171, 171, 171, 171, 171, 539, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3194
  | decide +kernel

theorem ok_root_2_5_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix3194 = some suffix3227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 119, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3227
  | decide +kernel

theorem ok_root_2_5_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix3227 = some suffix3260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3260
  | decide +kernel

theorem ok_root_2_5_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix3260 = some suffix3293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l ([0, 171, 171, 539, 171, 171, 171, 539, 171, 171, 171, 539, 171, 171, 171, 539, 171, 171, 171, 539, 171, 119, 171, 539, 171, 171, 171, 539, 171, 171, 171, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3293
  | decide +kernel

theorem ok_root_2_5_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix3293 = some suffix3326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3326
  | decide +kernel

theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_4.r suffix2286 = some suffix3326 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_2.r T4_5.r T5_4.r suffix2287 = some suffix3326
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_2_5_4_b7_b0
            · exact ok_root_2_5_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_2_5_4_b7_b2
            · exact ok_root_2_5_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_2_5_4_b7_b4
            · exact ok_root_2_5_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_2_5_4_b7_b6
            · exact ok_root_2_5_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_2_5_4_b7_b8
            · exact ok_root_2_5_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2647)
            · exact ok_root_2_5_4_b7_b10
            · exact ok_root_2_5_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
            · exact ok_root_2_5_4_b7_b12
            · exact ok_root_2_5_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
            · exact ok_root_2_5_4_b7_b14
            · exact ok_root_2_5_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_2_5_4_b7_b16
            · exact ok_root_2_5_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2906)
            · exact ok_root_2_5_4_b7_b18
            · exact ok_root_2_5_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
            · exact ok_root_2_5_4_b7_b20
            · exact ok_root_2_5_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_2_5_4_b7_b22
            · exact ok_root_2_5_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
            · exact ok_root_2_5_4_b7_b24
            · exact ok_root_2_5_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
            · exact ok_root_2_5_4_b7_b26
            · exact ok_root_2_5_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
            · exact ok_root_2_5_4_b7_b28
            · exact ok_root_2_5_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_2_5_4_b7_b30
            · exact ok_root_2_5_4_b7_b31

theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_4.l suffix3326 = some suffix3328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_4.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3328
  | decide +kernel

theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_4.r suffix3328 = some suffix3332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_4.r ([0, 3771168858879039698, 3861672160363812570, 4348244625757049702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3332
  | decide +kernel

theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_4.l suffix3332 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_4.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_4.r suffix3334 = some suffix3342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_4.r ([0, 4033433923689124830, 3790748987658424326, 4088238517581533190, 3155974913800110086, 3519275924300240690, 3460684789072270458, 3601044950067713030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3342
  | decide +kernel

theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_4.l suffix3342 = some suffix3349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_4.l ([0, 5, 3744359088205600802, 3761722430163261842, 3852199300293466194, 5, 3590335256286206482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3349
  | decide +kernel

theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_4.r suffix3349 = some suffix3506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_4.r ([0, 3887849067333556522, 3887632430140020818, 0, 787, 787, 787, 171, 787, 171, 171, 171, 787, 787, 787, 787, 787, 787, 171, 171, 171, 171, 171, 171, 171, 787, 787, 171, 0, 787, 171, 787, 171, 787, 171, 171, 787, 787, 787, 171, 787, 171, 171, 171, 171, 171, 171, 171, 4085510480473364858, 3869248535594440834, 0, 787, 171, 171, 171, 1079, 787, 787, 171, 3815898017630787802, 787, 787, 171, 1079, 1079, 1079, 1079, 171, 171, 171, 171, 1079, 171, 171, 171, 5, 171, 171, 171, 1079, 1079, 1079, 171, 0, 171, 171, 171, 171, 171, 1079, 171, 171, 787, 4409681152303208114, 171, 171, 1079, 1079, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 4050647628893918858, 4609031912655180662, 4049873418483406954, 4607742873331414754, 4176431887994066594, 4608600938448712670, 3563295714597411298, 0, 171, 171, 171, 3526325478380288906, 3098482775398894370, 3706821650516286074, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 3833415141236414738, 4120800741256386674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3506
  | decide +kernel

theorem ok_root_2_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_4.l suffix3506 = some suffix3515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_4.l ([0, 3879898415903020642, 4105659454253437894, 4014839433424541314, 4312772483531936702, 3555102647017019482, 3645658810799888002, 3653882909061814450, 3780564678275503810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3515
  | decide +kernel

theorem ok_root_2_5_4_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.l suffix3516 = some suffix3544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.l ([0, 787, 171, 787, 787, 171, 171, 787, 171, 787, 787, 171, 787, 787, 171, 171, 539, 171, 171, 171, 171, 171, 171, 787, 171, 171, 787, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3544
  | decide +kernel

theorem ok_root_2_5_4_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.r suffix3544 = some suffix3572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 787, 171, 171, 171, 171, 787, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3572
  | decide +kernel

theorem ok_root_2_5_4_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.l suffix3572 = some suffix3573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.l ([4214251500526235654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3573
  | decide +kernel

theorem ok_root_2_5_4_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.r suffix3573 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.r ([0, 787, 171, 171, 1, 787, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_2_5_4_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.l suffix3587 = some suffix3620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 4600985258794423102, 171, 787, 171, 4429681132744741906, 171, 1079, 171, 4456667614789243930, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3620
  | decide +kernel

theorem ok_root_2_5_4_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.r suffix3620 = some suffix3653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3653
  | decide +kernel

theorem ok_root_2_5_4_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.l suffix3653 = some suffix3682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.l ([0, 4610612650932728094, 171, 4403816426411626502, 3890537477904367622, 4610603880508895550, 171, 4439889255284338694, 3935617488868728838, 4610344301644345862, 4610788358170816542, 4610317947641164326, 4610744411973202014, 1, 171, 171, 4610595264846336230, 171, 171, 171, 1123, 171, 4393573265386247194, 171, 4610718212722913302, 4411552539594462250, 171, 4610256521002078726, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3682
  | decide +kernel

theorem ok_root_2_5_4_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.r suffix3682 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.r ([0, 171, 171, 1, 1, 171, 171, 3444847755315339270, 171, 171, 171, 171, 171, 1, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_2_5_4_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.l suffix3712 = some suffix3713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.l ([4258306153403913222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3713
  | decide +kernel

theorem ok_root_2_5_4_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.r suffix3713 = some suffix3714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.r ([4447764806359281670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3714
  | decide +kernel

theorem ok_root_2_5_4_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.l suffix3714 = some suffix3714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3714
  | decide +kernel

theorem ok_root_2_5_4_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.r suffix3714 = some suffix3715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3715
  | decide +kernel

theorem ok_root_2_5_4_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.l suffix3715 = some suffix3716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.l ([4411208797230470150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3716
  | decide +kernel

theorem ok_root_2_5_4_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.r suffix3716 = some suffix3717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.r ([4609604199117303822] ++ tail) = some tail from by
      intro tail
      rfl) suffix3717
  | decide +kernel

theorem ok_root_2_5_4_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.l suffix3717 = some suffix3718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.l ([4610088932305195166] ++ tail) = some tail from by
      intro tail
      rfl) suffix3718
  | decide +kernel

theorem ok_root_2_5_4_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.r suffix3718 = some suffix3719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.r ([3799554537184133126] ++ tail) = some tail from by
      intro tail
      rfl) suffix3719
  | decide +kernel

theorem ok_root_2_5_4_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.l suffix3719 = some suffix3741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 539, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3741
  | decide +kernel

theorem ok_root_2_5_4_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.r suffix3741 = some suffix3760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3760
  | decide +kernel

theorem ok_root_2_5_4_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.l suffix3760 = some suffix3777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.l ([0, 539, 171, 539, 171, 171, 539, 171, 539, 171, 4538075670407811590, 171, 171, 171, 539, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3777
  | decide +kernel

theorem ok_root_2_5_4_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.r suffix3777 = some suffix3796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3796
  | decide +kernel

theorem ok_root_2_5_4_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.l suffix3796 = some suffix3829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3829
  | decide +kernel

theorem ok_root_2_5_4_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.r suffix3829 = some suffix3862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3862
  | decide +kernel

theorem ok_root_2_5_4_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.l suffix3862 = some suffix3895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.l ([0, 171, 171, 539, 171, 171, 171, 539, 171, 171, 171, 4357526970662130686, 171, 171, 171, 4384495851939042322, 171, 171, 171, 539, 171, 171, 171, 171, 171, 171, 171, 539, 171, 171, 171, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3895
  | decide +kernel

theorem ok_root_2_5_4_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.r suffix3895 = some suffix3928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix3928
  | decide +kernel

theorem ok_root_2_5_4_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.l suffix3928 = some suffix3929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.l ([3825318466039060202] ++ tail) = some tail from by
      intro tail
      rfl) suffix3929
  | decide +kernel

theorem ok_root_2_5_4_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.r suffix3929 = some suffix3930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.r ([4104321603897136258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3930
  | decide +kernel

theorem ok_root_2_5_4_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.l suffix3930 = some suffix3931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.l ([3997001008709375058] ++ tail) = some tail from by
      intro tail
      rfl) suffix3931
  | decide +kernel

theorem ok_root_2_5_4_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.r suffix3931 = some suffix3932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.r ([4141362487868289030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3932
  | decide +kernel

theorem ok_root_2_5_4_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.l suffix3932 = some suffix3933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.l ([3933053155125761842] ++ tail) = some tail from by
      intro tail
      rfl) suffix3933
  | decide +kernel

theorem ok_root_2_5_4_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.r suffix3933 = some suffix3934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.r ([4328890420160369858] ++ tail) = some tail from by
      intro tail
      rfl) suffix3934
  | decide +kernel

theorem ok_root_2_5_4_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.l suffix3934 = some suffix3935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.l ([4131845295027786874] ++ tail) = some tail from by
      intro tail
      rfl) suffix3935
  | decide +kernel

theorem ok_root_2_5_4_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.r suffix3935 = some suffix3936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.r ([4375162846481543174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3936
  | decide +kernel

theorem ok_root_2_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_4.r suffix3515 = some suffix3936 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.r T3_2.r T4_5.r T5_4.r suffix3516 = some suffix3936
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3719)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
            · exact ok_root_2_5_4_b15_b0
            · exact ok_root_2_5_4_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3573)
            · exact ok_root_2_5_4_b15_b2
            · exact ok_root_2_5_4_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_2_5_4_b15_b4
            · exact ok_root_2_5_4_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_2_5_4_b15_b6
            · exact ok_root_2_5_4_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_2_5_4_b15_b8
            · exact ok_root_2_5_4_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_2_5_4_b15_b10
            · exact ok_root_2_5_4_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3716)
            · exact ok_root_2_5_4_b15_b12
            · exact ok_root_2_5_4_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3718)
            · exact ok_root_2_5_4_b15_b14
            · exact ok_root_2_5_4_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
            · exact ok_root_2_5_4_b15_b16
            · exact ok_root_2_5_4_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
            · exact ok_root_2_5_4_b15_b18
            · exact ok_root_2_5_4_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
            · exact ok_root_2_5_4_b15_b20
            · exact ok_root_2_5_4_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3895)
            · exact ok_root_2_5_4_b15_b22
            · exact ok_root_2_5_4_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
            · exact ok_root_2_5_4_b15_b24
            · exact ok_root_2_5_4_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
            · exact ok_root_2_5_4_b15_b26
            · exact ok_root_2_5_4_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3933)
            · exact ok_root_2_5_4_b15_b28
            · exact ok_root_2_5_4_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3935)
            · exact ok_root_2_5_4_b15_b30
            · exact ok_root_2_5_4_b15_b31

theorem ok_root_2_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_4.l suffix3936 = some suffix3937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_4.l ([1302968008041307358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3937
  | decide +kernel

theorem ok_root_2_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_4.r suffix3937 = some suffix3938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_4.r ([708299175791705806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3938
  | decide +kernel

theorem ok_root_2_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_4.l suffix3938 = some suffix3944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_4.l ([0, 5, 1766593190837624310, 2199959693462346434, 943517313951423566, 2713220208566212890] ++ tail) = some tail from by
      intro tail
      rfl) suffix3944
  | decide +kernel

theorem ok_root_2_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_4.r suffix3944 = some suffix3949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_4.r ([0, 32491062082760702, 6925620195699490, 2270798175482682406, 1731391844937374018] ++ tail) = some tail from by
      intro tail
      rfl) suffix3949
  | decide +kernel

theorem ok_root_2_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_4.l suffix3949 = some suffix3956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_4.l ([0, 2765666428584467910, 2242799833494970214, 2792239365508865598, 2323864429018365566, 3026813479924276430, 3008412010422770974] ++ tail) = some tail from by
      intro tail
      rfl) suffix3956
  | decide +kernel

theorem ok_root_2_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_4.r suffix3956 = some suffix3964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_4.r ([0, 1387115097269538790, 1684352586533670646, 779128147167129558, 2504008397352369606, 1675345301832461822, 2513015484745489702, 1882510867268611422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3964
  | decide +kernel

theorem ok_root_2_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_4.l suffix3964 = some suffix4106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_4.l ([0, 2550118559355247862, 451995171723157406, 2226620926005353474, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 2666552614430187134, 0, 119, 119, 119, 119, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 2361350751210683646, 0, 119, 119, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 539, 119, 5, 2910318345620298650, 3019218786818464170, 2748862192139901434, 3189427379139255162, 3017797943756332190, 3144967947244542562, 0, 539, 539, 539, 539, 539, 119, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 1495484263951712254, 527941278127063038, 2350887044173209446, 1711375360518389694, 1901161155209060198, 968889086122065918, 2370058360616655866, 2657131604396441054, 2441416888597618022] ++ tail) = some tail from by
      intro tail
      rfl) suffix4106
  | decide +kernel

theorem ok_root_2_5_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix4107 = some suffix4129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l ([0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 171, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix4129
  | decide +kernel

theorem ok_root_2_5_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix4129 = some suffix4136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r ([0, 539, 539, 539, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4136
  | decide +kernel

theorem ok_root_2_5_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix4136 = some suffix4158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l ([0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix4158
  | decide +kernel

theorem ok_root_2_5_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix4158 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r ([0, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_2_5_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix4165 = some suffix4198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l ([0, 119, 539, 119, 539, 119, 119, 119, 119, 539, 171, 539, 171, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 539, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix4198
  | decide +kernel

theorem ok_root_2_5_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix4198 = some suffix4225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r ([0, 539, 539, 21, 302256278849196030, 5458233115696958, 119, 6122543785729422, 171, 171, 171, 171, 171, 171, 171, 171, 539, 554282236718583806, 41249947847335934, 21, 539, 539, 539, 1094380382849290166, 536135888358068222, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix4225
  | decide +kernel

theorem ok_root_2_5_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix4225 = some suffix4258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l ([0, 119, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119, 539, 539, 539, 539, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix4258
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
