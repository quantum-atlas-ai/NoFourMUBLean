import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_10_9_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.l suffix12367 = some suffix12392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12392
  | decide +kernel

theorem ok_root_2_10_9_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.r suffix12392 = some suffix12393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.r ([2271599826785864402] ++ tail) = some tail from by
      intro tail
      rfl) suffix12393
  | decide +kernel

theorem ok_root_2_10_9_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.l suffix12393 = some suffix12426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12426
  | decide +kernel

theorem ok_root_2_10_9_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.r suffix12426 = some suffix12427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.r ([2946167803081387382] ++ tail) = some tail from by
      intro tail
      rfl) suffix12427
  | decide +kernel

theorem ok_root_2_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.r suffix12048 = some suffix12427 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.r suffix12049 = some suffix12427
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12071)
            · exact ok_root_2_10_9_b29_b0
            · exact ok_root_2_10_9_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
            · exact ok_root_2_10_9_b29_b2
            · exact ok_root_2_10_9_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12122)
            · exact ok_root_2_10_9_b29_b4
            · exact ok_root_2_10_9_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12156)
            · exact ok_root_2_10_9_b29_b6
            · exact ok_root_2_10_9_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12179)
            · exact ok_root_2_10_9_b29_b8
            · exact ok_root_2_10_9_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12203)
            · exact ok_root_2_10_9_b29_b10
            · exact ok_root_2_10_9_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
            · exact ok_root_2_10_9_b29_b12
            · exact ok_root_2_10_9_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12271)
            · exact ok_root_2_10_9_b29_b14
            · exact ok_root_2_10_9_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12283)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12273)
            · exact ok_root_2_10_9_b29_b16
            · exact ok_root_2_10_9_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12283)
            · exact ok_root_2_10_9_b29_b18
            · exact ok_root_2_10_9_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12310)
            · exact ok_root_2_10_9_b29_b20
            · exact ok_root_2_10_9_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12342)
            · exact ok_root_2_10_9_b29_b22
            · exact ok_root_2_10_9_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12350)
            · exact ok_root_2_10_9_b29_b24
            · exact ok_root_2_10_9_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12366)
            · exact ok_root_2_10_9_b29_b26
            · exact ok_root_2_10_9_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12392)
            · exact ok_root_2_10_9_b29_b28
            · exact ok_root_2_10_9_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12426)
            · exact ok_root_2_10_9_b29_b30
            · exact ok_root_2_10_9_b29_b31

theorem ok_root_2_10_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.l suffix12428 = some suffix12456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 3609111155760437458, 551, 551, 551, 551, 551, 551, 3880013459907155746, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12456
  | decide +kernel

theorem ok_root_2_10_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.r suffix12456 = some suffix12478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.r ([0, 5, 551, 5, 5, 5, 5, 551, 3653636661415254370, 5, 3441804665400859314, 5, 551, 3360044822416071666, 551, 5, 3708242909405911282, 3545523744665508426, 551, 3563349053053868642, 551, 3599540740843116978] ++ tail) = some tail from by
      intro tail
      rfl) suffix12478
  | decide +kernel

theorem ok_root_2_10_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.l suffix12478 = some suffix12479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.l ([3389147411355015570] ++ tail) = some tail from by
      intro tail
      rfl) suffix12479
  | decide +kernel

theorem ok_root_2_10_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.r suffix12479 = some suffix12480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.r ([3361509649810463330] ++ tail) = some tail from by
      intro tail
      rfl) suffix12480
  | decide +kernel

theorem ok_root_2_10_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.l suffix12480 = some suffix12513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 299, 299, 551, 551, 551, 551, 551, 551, 299, 299, 551, 551, 551, 551, 551, 551, 551, 299, 551, 551, 551, 551, 551, 551, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12513
  | decide +kernel

theorem ok_root_2_10_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.r suffix12513 = some suffix12546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.r ([0, 551, 3517917250092800698, 551, 5, 299, 299, 551, 3590071686944266802, 551, 595, 551, 5, 299, 299, 551, 595, 551, 551, 551, 3463777314754534154, 299, 551, 551, 551, 551, 551, 551, 551, 299, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12546
  | decide +kernel

theorem ok_root_2_10_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.l suffix12546 = some suffix12547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.l ([3528504119323007242] ++ tail) = some tail from by
      intro tail
      rfl) suffix12547
  | decide +kernel

theorem ok_root_2_10_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.r suffix12547 = some suffix12548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.r ([3464731956170725954] ++ tail) = some tail from by
      intro tail
      rfl) suffix12548
  | decide +kernel

theorem ok_root_2_10_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.l suffix12548 = some suffix12549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.l ([3908173901515216610] ++ tail) = some tail from by
      intro tail
      rfl) suffix12549
  | decide +kernel

theorem ok_root_2_10_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.r suffix12549 = some suffix12566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.r ([0, 4015042052231272138, 551, 3861330138243274762, 5, 4375884416233247946, 4123128391773722242, 4069393127830460114, 3834501934090295434, 551, 535, 551, 3807295816016599106, 4538757323421668426, 551, 535, 4358028518869701858] ++ tail) = some tail from by
      intro tail
      rfl) suffix12566
  | decide +kernel

theorem ok_root_2_10_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.l suffix12566 = some suffix12566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12566
  | decide +kernel

theorem ok_root_2_10_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.r suffix12566 = some suffix12567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.r ([3690905826559531282] ++ tail) = some tail from by
      intro tail
      rfl) suffix12567
  | decide +kernel

theorem ok_root_2_10_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.l suffix12567 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 299, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_2_10_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.r suffix12596 = some suffix12629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.r ([0, 551, 595, 551, 595, 299, 299, 551, 595, 551, 595, 4258483023030261050, 595, 551, 595, 551, 595, 551, 535, 551, 551, 299, 535, 551, 551, 551, 535, 551, 595, 551, 535, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12629
  | decide +kernel

theorem ok_root_2_10_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.l suffix12629 = some suffix12630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.l ([4015719925657171658] ++ tail) = some tail from by
      intro tail
      rfl) suffix12630
  | decide +kernel

theorem ok_root_2_10_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.r suffix12630 = some suffix12631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.r ([3834748507659442314] ++ tail) = some tail from by
      intro tail
      rfl) suffix12631
  | decide +kernel

theorem ok_root_2_10_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.l suffix12631 = some suffix12659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 3433602754319227394, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12659
  | decide +kernel

theorem ok_root_2_10_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.r suffix12659 = some suffix12678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.l T5_9.l.r ([0, 2645906185832464382, 551, 2927346976720960998, 551, 3251817693912767646, 551, 3315545155469057174, 551, 551, 551, 3464208331491515138, 551, 551, 2281488836117503998, 551, 551, 551, 3116999812516421182] ++ tail) = some tail from by
      intro tail
      rfl) suffix12678
  | decide +kernel

theorem ok_root_2_10_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.l suffix12678 = some suffix12679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.l ([2903216116199734122] ++ tail) = some tail from by
      intro tail
      rfl) suffix12679
  | decide +kernel

theorem ok_root_2_10_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.r suffix12679 = some suffix12680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.r.r T5_9.l.r ([3118341734984064214] ++ tail) = some tail from by
      intro tail
      rfl) suffix12680
  | decide +kernel

theorem ok_root_2_10_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.l suffix12680 = some suffix12713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12713
  | decide +kernel

theorem ok_root_2_10_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.r suffix12713 = some suffix12746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.l T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12746
  | decide +kernel

theorem ok_root_2_10_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.l suffix12746 = some suffix12747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.l ([2974948589803330298] ++ tail) = some tail from by
      intro tail
      rfl) suffix12747
  | decide +kernel

theorem ok_root_2_10_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.r suffix12747 = some suffix12764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.r.r T5_9.l.r ([0, 551, 551, 3441021865131252618, 551, 3554298105136421418, 551, 551, 551, 551, 551, 3432472414263450386, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12764
  | decide +kernel

theorem ok_root_2_10_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.l suffix12764 = some suffix12778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12778
  | decide +kernel

theorem ok_root_2_10_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.r suffix12778 = some suffix12797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.l T5_9.l.r ([0, 4160331500182591290, 3771627190358120954, 551, 535, 551, 3780309342343928074, 551, 535, 551, 4204633135071106730, 2751266336546654402, 551, 535, 551, 3645377051625528130, 551, 535, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12797
  | decide +kernel

theorem ok_root_2_10_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.l suffix12797 = some suffix12798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12798
  | decide +kernel

theorem ok_root_2_10_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.r suffix12798 = some suffix12799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.r.r T5_9.l.r ([3673392907345206026] ++ tail) = some tail from by
      intro tail
      rfl) suffix12799
  | decide +kernel

theorem ok_root_2_10_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.l suffix12799 = some suffix12829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12829
  | decide +kernel

theorem ok_root_2_10_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.r suffix12829 = some suffix12862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.l T5_9.l.r ([0, 551, 535, 551, 551, 551, 535, 551, 551, 535, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12862
  | decide +kernel

theorem ok_root_2_10_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.l suffix12862 = some suffix12863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.l ([3110680362495404034] ++ tail) = some tail from by
      intro tail
      rfl) suffix12863
  | decide +kernel

theorem ok_root_2_10_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.r suffix12863 = some suffix12881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.r.r T5_9.l.r ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12881
  | decide +kernel

theorem ok_root_2_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_9.l suffix12427 = some suffix12881 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.r T5_9.l suffix12428 = some suffix12881
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12548)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12456)
            · exact ok_root_2_10_9_b30_b0
            · exact ok_root_2_10_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12479)
            · exact ok_root_2_10_9_b30_b2
            · exact ok_root_2_10_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12513)
            · exact ok_root_2_10_9_b30_b4
            · exact ok_root_2_10_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12547)
            · exact ok_root_2_10_9_b30_b6
            · exact ok_root_2_10_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12549)
            · exact ok_root_2_10_9_b30_b8
            · exact ok_root_2_10_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12566)
            · exact ok_root_2_10_9_b30_b10
            · exact ok_root_2_10_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_2_10_9_b30_b12
            · exact ok_root_2_10_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12630)
            · exact ok_root_2_10_9_b30_b14
            · exact ok_root_2_10_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12764)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12659)
            · exact ok_root_2_10_9_b30_b16
            · exact ok_root_2_10_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12679)
            · exact ok_root_2_10_9_b30_b18
            · exact ok_root_2_10_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12713)
            · exact ok_root_2_10_9_b30_b20
            · exact ok_root_2_10_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
            · exact ok_root_2_10_9_b30_b22
            · exact ok_root_2_10_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12778)
            · exact ok_root_2_10_9_b30_b24
            · exact ok_root_2_10_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12798)
            · exact ok_root_2_10_9_b30_b26
            · exact ok_root_2_10_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12829)
            · exact ok_root_2_10_9_b30_b28
            · exact ok_root_2_10_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12863)
            · exact ok_root_2_10_9_b30_b30
            · exact ok_root_2_10_9_b30_b31

theorem ok_root_2_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_9.r suffix12881 = some suffix12976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_9.r ([0, 3423860081794489282, 3499752970235419670, 3431750006204472494, 3450644695997225778, 3798481173299075610, 0, 595, 595, 595, 595, 595, 595, 535, 595, 595, 595, 595, 535, 535, 595, 535, 535, 595, 595, 535, 535, 595, 535, 535, 595, 595, 3887352302553537330, 3717038779299535282, 3099072481869234174, 0, 2729188344134851918, 3044440704454859966, 595, 2603087434334829830, 3035433487995174038, 535, 595, 595, 551, 595, 551, 595, 2206770229199220318, 2215777497114758686, 2233791852724981174, 2612094702233443686, 595, 595, 595, 551, 595, 551, 595, 2864295808978566606, 3278936104014716390, 3758210867524354046, 0, 535, 535, 595, 595, 535, 535, 551, 595, 535, 535, 595, 595, 535, 535, 551, 595, 535, 535, 595, 535, 535, 551, 595, 535, 535, 595, 535, 535, 551, 535, 3832569144839225086, 4608486152465866718] ++ tail) = some tail from by
      intro tail
      rfl) suffix12976
  | decide +kernel

theorem ok_root_2_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_10.v).add T5_9.v) T1_8 T2_1 T3_2 T4_10 T5_9 suffix8561 = some suffix12976 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_2 T4_10 T5_9 suffix8562 = some suffix12976
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8659)
            · exact ok_root_2_10_9_b0
            · exact ok_root_2_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
            · exact ok_root_2_10_9_b2
            · exact ok_root_2_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
            · exact ok_root_2_10_9_b4
            · exact ok_root_2_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
            · exact ok_root_2_10_9_b6
            · exact ok_root_2_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_2_10_9_b8
            · exact ok_root_2_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9161)
            · exact ok_root_2_10_9_b10
            · exact ok_root_2_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9814)
            · exact ok_root_2_10_9_b12
            · exact ok_root_2_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
            · exact ok_root_2_10_9_b14
            · exact ok_root_2_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10819)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10077)
            · exact ok_root_2_10_9_b16
            · exact ok_root_2_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
            · exact ok_root_2_10_9_b18
            · exact ok_root_2_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10654)
            · exact ok_root_2_10_9_b20
            · exact ok_root_2_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10816)
            · exact ok_root_2_10_9_b22
            · exact ok_root_2_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11008)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10994)
            · exact ok_root_2_10_9_b24
            · exact ok_root_2_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11007)
            · exact ok_root_2_10_9_b26
            · exact ok_root_2_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12048)
            · exact ok_root_2_10_9_b28
            · exact ok_root_2_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12881)
            · exact ok_root_2_10_9_b30
            · exact ok_root_2_10_9_b31

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix12976 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([0, 4608058068138662298, 3572665130197715650, 4607310726145752518] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix12980 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix6621 = some suffix12980 := by
  have h12 : allH [] run_root_2_10 suffix12980 = some suffix12980 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix12980 = some suffix12990 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([2227569774710234074, 1246093309546339990, 0, 2146857944409447734, 2182482181153422742, 2669019667037891258, 0, 2469832725687705062, 3128070685075799254, 3379409544156290190] ++ tail) = some tail from by
      intro tail
      rfl) suffix12990
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix2999 = some suffix12990 := by
  have h12 : allH [] run_root_2 suffix12990 = some suffix12990 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add v.v) T1_8 T2_1 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix12990 = some suffix12992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([2452468237917494558, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12992
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix12992 = some suffix12994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([3153719533983919966, 2902133281931177462] ++ tail) = some tail from by
      intro tail
      rfl) suffix12994
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix12994 = some suffix12996 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([3536946945977576090, 3262491199958936378] ++ tail) = some tail from by
      intro tail
      rfl) suffix12996
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix12996 = some suffix13004 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([4239532126281173322, 3889016614989966130, 0, 4600630235743913994, 4609233798577104450, 0, 9, 4048741668921730986] ++ tail) = some tail from by
      intro tail
      rfl) suffix13004
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix13004 = some suffix13018 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([3753618355108522170, 3461306591768775314, 0, 4060865883192472738, 4610235390156071430, 4160521219473657862, 0, 3836104878572999350, 3988994908172579198, 9, 3556969784035168262, 3228392604311465990, 0, 4581000855371466250] ++ tail) = some tail from by
      intro tail
      rfl) suffix13018
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix13018 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([3646745824520250286, 0, 3255263514896642054, 2976058698339069958, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_9.v).add v.v) T1_8 T2_1 T3_3 T4_9 v

theorem ok_root_3_9_0 : run_root_3_9 T5_0 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix13023 = some suffix13023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13023
  | decide +kernel

theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix13023 = some suffix13102 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_8 ([0, 0, 2461334885611151366, 5905265491511370, 16512279839240734, 1052987942537236486, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 0, 1, 1426653491018346502, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 1, 1, 0, 21, 8178693155034086, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 21, 21, 299, 299, 7127371865511354, 21, 0, 458555054824092350, 882545463352168454, 0, 299, 299, 299, 299, 299, 299, 299, 299, 431471471714366962, 720362112416740214, 299, 299, 801162550908548138, 1220472914470334990, 299, 327, 575561637319143566, 1796494128959696902, 53275231455802762, 918511648531018358] ++ tail) = some tail from by
      intro tail
      rfl) suffix13102
  | decide +kernel

theorem ok_root_3_9_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_9.l T5_9.l suffix13103 = some suffix13103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13103
  | decide +kernel

theorem ok_root_3_9_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_9.l T5_9.r suffix13103 = some suffix13103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13103
  | decide +kernel

theorem ok_root_3_9_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_9.r T5_9.l suffix13103 = some suffix13148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_9.r T5_9.l ([0, 1496551697540993686, 1609059675823366682, 2621101833423743082, 571964123196541966, 6193785171998170, 9, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 356248995828815122, 1396122511399815562] ++ tail) = some tail from by
      intro tail
      rfl) suffix13148
  | decide +kernel

theorem ok_root_3_9_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_9.r T5_9.r suffix13148 = some suffix13150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_9.r T5_9.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix13150
  | decide +kernel

theorem ok_root_3_9_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_9.l T5_9.l suffix13150 = some suffix13150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13150
  | decide +kernel

theorem ok_root_3_9_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_9.l T5_9.r suffix13150 = some suffix13150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13150
  | decide +kernel

theorem ok_root_3_9_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_9.r T5_9.l suffix13150 = some suffix13150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13150
  | decide +kernel

theorem ok_root_3_9_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_9.r T5_9.r suffix13150 = some suffix13150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_9.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13150
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
