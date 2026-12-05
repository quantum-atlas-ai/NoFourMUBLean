import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_10_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_8.r suffix8264 = some suffix8544 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.l T5_8.r suffix8265 = some suffix8544
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8408)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8266)
            · exact ok_root_2_10_8_b29_b0
            · exact ok_root_2_10_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
            · exact ok_root_2_10_8_b29_b2
            · exact ok_root_2_10_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_2_10_8_b29_b4
            · exact ok_root_2_10_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_2_10_8_b29_b6
            · exact ok_root_2_10_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_2_10_8_b29_b8
            · exact ok_root_2_10_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
            · exact ok_root_2_10_8_b29_b10
            · exact ok_root_2_10_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8405)
            · exact ok_root_2_10_8_b29_b12
            · exact ok_root_2_10_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8407)
            · exact ok_root_2_10_8_b29_b14
            · exact ok_root_2_10_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8409)
            · exact ok_root_2_10_8_b29_b16
            · exact ok_root_2_10_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8441)
            · exact ok_root_2_10_8_b29_b18
            · exact ok_root_2_10_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8473)
            · exact ok_root_2_10_8_b29_b20
            · exact ok_root_2_10_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
            · exact ok_root_2_10_8_b29_b22
            · exact ok_root_2_10_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
            · exact ok_root_2_10_8_b29_b24
            · exact ok_root_2_10_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
            · exact ok_root_2_10_8_b29_b26
            · exact ok_root_2_10_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8542)
            · exact ok_root_2_10_8_b29_b28
            · exact ok_root_2_10_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
            · exact ok_root_2_10_8_b29_b30
            · exact ok_root_2_10_8_b29_b31

theorem ok_root_2_10_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_8.l suffix8544 = some suffix8544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8544
  | decide +kernel

theorem ok_root_2_10_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_8.r suffix8544 = some suffix8561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_2.r T4_10.r T5_8.r ([0, 2795846271717754466, 3182989091860461450, 3317820244269258826, 2813878417032267034, 3227933004035511834, 3380712378231904082, 3282270061226837482, 3354345436429517922, 9, 2219349909840799970, 9, 2102344327704577714, 1845230551525235042, 2570257314973395050, 9, 2579760905074058786] ++ tail) = some tail from by
      intro tail
      rfl) suffix8561
  | decide +kernel

theorem ok_root_2_10_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_10.v).add T5_8.v) T1_8 T2_1 T3_2 T4_10 T5_8 suffix6622 = some suffix8561 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_2 T4_10 T5_8 suffix6623 = some suffix8561
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7487)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7271)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
            · exact ok_root_2_10_8_b0
            · exact ok_root_2_10_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6834)
            · exact ok_root_2_10_8_b2
            · exact ok_root_2_10_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
            · exact ok_root_2_10_8_b4
            · exact ok_root_2_10_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
            · exact ok_root_2_10_8_b6
            · exact ok_root_2_10_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
            · exact ok_root_2_10_8_b8
            · exact ok_root_2_10_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_2_10_8_b10
            · exact ok_root_2_10_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
            · exact ok_root_2_10_8_b12
            · exact ok_root_2_10_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
            · exact ok_root_2_10_8_b14
            · exact ok_root_2_10_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8180)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7488)
            · exact ok_root_2_10_8_b16
            · exact ok_root_2_10_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7654)
            · exact ok_root_2_10_8_b18
            · exact ok_root_2_10_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7656)
            · exact ok_root_2_10_8_b20
            · exact ok_root_2_10_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8134)
            · exact ok_root_2_10_8_b22
            · exact ok_root_2_10_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8181)
            · exact ok_root_2_10_8_b24
            · exact ok_root_2_10_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
            · exact ok_root_2_10_8_b26
            · exact ok_root_2_10_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8264)
            · exact ok_root_2_10_8_b28
            · exact ok_root_2_10_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
            · exact ok_root_2_10_8_b30
            · exact ok_root_2_10_8_b31

theorem ok_root_2_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_9.l suffix8562 = some suffix8659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_9.l ([0, 5, 5, 0, 299, 299, 5, 1455, 299, 1455, 1455, 5, 535, 299, 535, 5, 5, 5, 5, 5, 0, 1455, 1455, 1455, 299, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 2837626415929630262, 5, 0, 1455, 5, 535, 1455, 1455, 535, 535, 5, 5, 5, 0, 1455, 535, 1455, 299, 535, 1455, 1455, 535, 535, 1455, 5, 299, 535, 1455, 535, 535, 535, 1455, 1455, 535, 535, 551, 1455, 535, 535, 1455, 535, 535, 535, 535, 535, 2618699262329888382, 0, 1455, 5, 5, 1455, 1455, 1455, 5, 5, 5, 551, 1455, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8659
  | decide +kernel

theorem ok_root_2_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_9.r suffix8659 = some suffix8660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_9.r ([3298695105942133418] ++ tail) = some tail from by
      intro tail
      rfl) suffix8660
  | decide +kernel

theorem ok_root_2_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_9.l suffix8660 = some suffix8661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_9.l ([2740786489620175410] ++ tail) = some tail from by
      intro tail
      rfl) suffix8661
  | decide +kernel

theorem ok_root_2_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_9.r suffix8661 = some suffix8661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8661
  | decide +kernel

theorem ok_root_2_10_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l suffix8662 = some suffix8663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l ([3198530859279850130] ++ tail) = some tail from by
      intro tail
      rfl) suffix8663
  | decide +kernel

theorem ok_root_2_10_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r suffix8663 = some suffix8664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r ([3251931691333196806] ++ tail) = some tail from by
      intro tail
      rfl) suffix8664
  | decide +kernel

theorem ok_root_2_10_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l suffix8664 = some suffix8665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8665
  | decide +kernel

theorem ok_root_2_10_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r suffix8665 = some suffix8665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8665
  | decide +kernel

theorem ok_root_2_10_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l suffix8665 = some suffix8666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l ([3188881841893415602] ++ tail) = some tail from by
      intro tail
      rfl) suffix8666
  | decide +kernel

theorem ok_root_2_10_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r suffix8666 = some suffix8667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r ([3044440696032779234] ++ tail) = some tail from by
      intro tail
      rfl) suffix8667
  | decide +kernel

theorem ok_root_2_10_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l suffix8667 = some suffix8668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l ([3351644755174890002] ++ tail) = some tail from by
      intro tail
      rfl) suffix8668
  | decide +kernel

theorem ok_root_2_10_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r suffix8668 = some suffix8668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8668
  | decide +kernel

theorem ok_root_2_10_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l suffix8668 = some suffix8700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8700
  | decide +kernel

theorem ok_root_2_10_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r suffix8700 = some suffix8701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r ([3545342845734885898] ++ tail) = some tail from by
      intro tail
      rfl) suffix8701
  | decide +kernel

theorem ok_root_2_10_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l suffix8701 = some suffix8702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l ([3519073849956112546] ++ tail) = some tail from by
      intro tail
      rfl) suffix8702
  | decide +kernel

theorem ok_root_2_10_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r suffix8702 = some suffix8703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8703
  | decide +kernel

theorem ok_root_2_10_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l suffix8703 = some suffix8729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8729
  | decide +kernel

theorem ok_root_2_10_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r suffix8729 = some suffix8730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r ([3625633840954874370] ++ tail) = some tail from by
      intro tail
      rfl) suffix8730
  | decide +kernel

theorem ok_root_2_10_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l suffix8730 = some suffix8731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l ([3635868562209380394] ++ tail) = some tail from by
      intro tail
      rfl) suffix8731
  | decide +kernel

theorem ok_root_2_10_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r suffix8731 = some suffix8732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r ([3581240173519706570] ++ tail) = some tail from by
      intro tail
      rfl) suffix8732
  | decide +kernel

theorem ok_root_2_10_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l suffix8732 = some suffix8759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.l ([0, 299, 1455, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 1455, 1455, 299, 299, 299, 1455, 299, 299, 299, 1455, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8759
  | decide +kernel

theorem ok_root_2_10_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r suffix8759 = some suffix8760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_9.l.r ([2603087511878581742] ++ tail) = some tail from by
      intro tail
      rfl) suffix8760
  | decide +kernel

theorem ok_root_2_10_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l suffix8760 = some suffix8761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.l ([2928359080835685314] ++ tail) = some tail from by
      intro tail
      rfl) suffix8761
  | decide +kernel

theorem ok_root_2_10_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r suffix8761 = some suffix8762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_9.l.r ([3035794282326793430] ++ tail) = some tail from by
      intro tail
      rfl) suffix8762
  | decide +kernel

theorem ok_root_2_10_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l suffix8762 = some suffix8787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8787
  | decide +kernel

theorem ok_root_2_10_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r suffix8787 = some suffix8788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_9.l.r ([2359893209134390526] ++ tail) = some tail from by
      intro tail
      rfl) suffix8788
  | decide +kernel

theorem ok_root_2_10_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l suffix8788 = some suffix8789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.l ([2900792391776607254] ++ tail) = some tail from by
      intro tail
      rfl) suffix8789
  | decide +kernel

theorem ok_root_2_10_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r suffix8789 = some suffix8790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_9.l.r ([2927347303071390950] ++ tail) = some tail from by
      intro tail
      rfl) suffix8790
  | decide +kernel

theorem ok_root_2_10_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l suffix8790 = some suffix8823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8823
  | decide +kernel

theorem ok_root_2_10_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r suffix8823 = some suffix8854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_9.l.r ([0, 299, 5, 299, 299, 299, 5, 299, 535, 299, 535, 299, 299, 299, 299, 535, 535, 1455, 5, 299, 535, 299, 2720181127733812526, 299, 535, 535, 535, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8854
  | decide +kernel

theorem ok_root_2_10_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l suffix8854 = some suffix8886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.l ([0, 299, 5, 5, 299, 299, 299, 5, 299, 299, 5, 5, 299, 299, 299, 299, 551, 1455, 551, 5, 299, 299, 551, 5, 299, 551, 551, 5, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8886
  | decide +kernel

theorem ok_root_2_10_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r suffix8886 = some suffix8887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_9.l.r ([3306652305692039994] ++ tail) = some tail from by
      intro tail
      rfl) suffix8887
  | decide +kernel

theorem ok_root_2_10_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l suffix8887 = some suffix8920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8920
  | decide +kernel

theorem ok_root_2_10_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r suffix8920 = some suffix8953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8953
  | decide +kernel

theorem ok_root_2_10_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l suffix8953 = some suffix8986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix8986
  | decide +kernel

theorem ok_root_2_10_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r suffix8986 = some suffix8987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_9.l.r ([3351055215456426882] ++ tail) = some tail from by
      intro tail
      rfl) suffix8987
  | decide +kernel

theorem ok_root_2_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_9.l suffix8661 = some suffix8987 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.l T3_2.r T4_10.l T5_9.l suffix8662 = some suffix8987
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8732)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8668)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
            · exact ok_root_2_10_9_b4_b0
            · exact ok_root_2_10_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8665)
            · exact ok_root_2_10_9_b4_b2
            · exact ok_root_2_10_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8666)
            · exact ok_root_2_10_9_b4_b4
            · exact ok_root_2_10_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8668)
            · exact ok_root_2_10_9_b4_b6
            · exact ok_root_2_10_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8700)
            · exact ok_root_2_10_9_b4_b8
            · exact ok_root_2_10_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8702)
            · exact ok_root_2_10_9_b4_b10
            · exact ok_root_2_10_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8729)
            · exact ok_root_2_10_9_b4_b12
            · exact ok_root_2_10_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8731)
            · exact ok_root_2_10_9_b4_b14
            · exact ok_root_2_10_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8790)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8759)
            · exact ok_root_2_10_9_b4_b16
            · exact ok_root_2_10_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8761)
            · exact ok_root_2_10_9_b4_b18
            · exact ok_root_2_10_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8787)
            · exact ok_root_2_10_9_b4_b20
            · exact ok_root_2_10_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8789)
            · exact ok_root_2_10_9_b4_b22
            · exact ok_root_2_10_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8823)
            · exact ok_root_2_10_9_b4_b24
            · exact ok_root_2_10_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_2_10_9_b4_b26
            · exact ok_root_2_10_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8920)
            · exact ok_root_2_10_9_b4_b28
            · exact ok_root_2_10_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8986)
            · exact ok_root_2_10_9_b4_b30
            · exact ok_root_2_10_9_b4_b31

theorem ok_root_2_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_9.r suffix8987 = some suffix8994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_9.r ([0, 3553830835364830042, 3359692360895617842, 3143518926290640230, 3351133890864487478, 2783231170589998142, 3224584577997929534] ++ tail) = some tail from by
      intro tail
      rfl) suffix8994
  | decide +kernel

theorem ok_root_2_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_9.l suffix8994 = some suffix9001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_9.l ([0, 5, 3135498532887206658, 3307413678017485226, 5, 3397195571377740146, 3396619135738714802] ++ tail) = some tail from by
      intro tail
      rfl) suffix9001
  | decide +kernel

theorem ok_root_2_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_9.r suffix9001 = some suffix9002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_9.r ([3216760598666681098] ++ tail) = some tail from by
      intro tail
      rfl) suffix9002
  | decide +kernel

theorem ok_root_2_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_9.l suffix9002 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_9.l ([0, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 535, 535, 5, 535, 535, 5, 5, 5, 535, 5, 5, 535, 535, 5, 5, 3825731186534127698, 5, 5, 4304515817220871578, 4610813566042256246, 4348940176513308170, 5, 5, 3300545930436025406, 3691158977569102394, 5, 0, 535, 535, 5, 535, 535, 535, 535, 535, 535, 535, 5, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 551, 535, 5, 5, 5, 5, 4322122635476472962, 535, 5, 5, 3564469940473829786, 4278417095643182594, 4385860711427872786, 0, 535, 535, 4611078499913085566, 5, 535, 535, 4611078534298104278, 535, 3927137380743004310, 535, 4611174990724100582, 535, 535, 4215289059889435198, 535, 535, 535, 535, 535, 535, 535, 3927137603795984702, 535, 4611118934429575542, 4214426876082394634, 4015568662801946594] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_2_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_9.r suffix9154 = some suffix9160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_9.r ([0, 5, 4186388008557090754, 3798189486219729762, 4519978578275735802, 3898017298283239698] ++ tail) = some tail from by
      intro tail
      rfl) suffix9160
  | decide +kernel

theorem ok_root_2_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_9.l suffix9160 = some suffix9161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_9.l ([3164406200359983498] ++ tail) = some tail from by
      intro tail
      rfl) suffix9161
  | decide +kernel

theorem ok_root_2_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_9.r suffix9161 = some suffix9161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9161
  | decide +kernel

theorem ok_root_2_10_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l suffix9162 = some suffix9195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 5, 299, 299, 299, 299, 4520060851050255206, 4240265653707085202, 5, 5, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 535, 4375769844151227474, 4123049038293505586, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix9195
  | decide +kernel

theorem ok_root_2_10_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r suffix9195 = some suffix9225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r ([0, 5, 5, 5, 299, 3644211300344535634, 299, 4023617698263996242, 5, 5, 4077555379397990170, 3869914666134149306, 5, 5, 535, 535, 5, 5, 299, 535, 299, 5, 535, 535, 535, 5, 299, 535, 299, 3797839600076986618] ++ tail) = some tail from by
      intro tail
      rfl) suffix9225
  | decide +kernel

theorem ok_root_2_10_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l suffix9225 = some suffix9226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l ([3852859243040347858] ++ tail) = some tail from by
      intro tail
      rfl) suffix9226
  | decide +kernel

theorem ok_root_2_10_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r suffix9226 = some suffix9227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r ([3744323946732853322] ++ tail) = some tail from by
      intro tail
      rfl) suffix9227
  | decide +kernel

theorem ok_root_2_10_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l suffix9227 = some suffix9259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix9259
  | decide +kernel

theorem ok_root_2_10_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r suffix9259 = some suffix9291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r ([0, 299, 3652954642729409178, 299, 5, 299, 299, 299, 299, 3905736789461047482, 299, 3824817256022415586, 299, 3950508954643077306, 299, 3860674563687848170, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix9291
  | decide +kernel

theorem ok_root_2_10_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l suffix9291 = some suffix9292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l ([4041817153970640282] ++ tail) = some tail from by
      intro tail
      rfl) suffix9292
  | decide +kernel

theorem ok_root_2_10_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r suffix9292 = some suffix9293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r ([3897085883412649914] ++ tail) = some tail from by
      intro tail
      rfl) suffix9293
  | decide +kernel

theorem ok_root_2_10_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l suffix9293 = some suffix9294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l ([4610681830973501734] ++ tail) = some tail from by
      intro tail
      rfl) suffix9294
  | decide +kernel

theorem ok_root_2_10_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r suffix9294 = some suffix9295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r ([4609946842547950610] ++ tail) = some tail from by
      intro tail
      rfl) suffix9295
  | decide +kernel

theorem ok_root_2_10_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l suffix9295 = some suffix9296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l ([4339916599843624018] ++ tail) = some tail from by
      intro tail
      rfl) suffix9296
  | decide +kernel

theorem ok_root_2_10_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r suffix9296 = some suffix9297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r ([4105192441512990314] ++ tail) = some tail from by
      intro tail
      rfl) suffix9297
  | decide +kernel

theorem ok_root_2_10_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l suffix9297 = some suffix9298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l ([4178024074398670854] ++ tail) = some tail from by
      intro tail
      rfl) suffix9298
  | decide +kernel

theorem ok_root_2_10_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r suffix9298 = some suffix9299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.l.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r ([4609639228652327382] ++ tail) = some tail from by
      intro tail
      rfl) suffix9299
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
