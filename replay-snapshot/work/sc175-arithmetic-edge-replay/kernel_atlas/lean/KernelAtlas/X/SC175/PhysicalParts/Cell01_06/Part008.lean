import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_5_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9976 = some suffix9977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r ([2900325756650482266] ++ tail) = some tail from by
      intro tail
      rfl) suffix9977
  | decide +kernel

theorem ok_root_3_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_4.r suffix9651 = some suffix9977 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.r T3_3.l T4_5.r T5_4.r suffix9652 = some suffix9977
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9907)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9849)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
            · exact ok_root_3_5_4_b27_b0
            · exact ok_root_3_5_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9719)
            · exact ok_root_3_5_4_b27_b2
            · exact ok_root_3_5_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9753)
            · exact ok_root_3_5_4_b27_b4
            · exact ok_root_3_5_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_3_5_4_b27_b6
            · exact ok_root_3_5_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9850)
            · exact ok_root_3_5_4_b27_b8
            · exact ok_root_3_5_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9852)
            · exact ok_root_3_5_4_b27_b10
            · exact ok_root_3_5_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
            · exact ok_root_3_5_4_b27_b12
            · exact ok_root_3_5_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
            · exact ok_root_3_5_4_b27_b14
            · exact ok_root_3_5_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9908)
            · exact ok_root_3_5_4_b27_b16
            · exact ok_root_3_5_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9910)
            · exact ok_root_3_5_4_b27_b18
            · exact ok_root_3_5_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
            · exact ok_root_3_5_4_b27_b20
            · exact ok_root_3_5_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
            · exact ok_root_3_5_4_b27_b22
            · exact ok_root_3_5_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
            · exact ok_root_3_5_4_b27_b24
            · exact ok_root_3_5_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9973)
            · exact ok_root_3_5_4_b27_b26
            · exact ok_root_3_5_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
            · exact ok_root_3_5_4_b27_b28
            · exact ok_root_3_5_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_3_5_4_b27_b30
            · exact ok_root_3_5_4_b27_b31

theorem ok_root_3_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_4.l suffix9977 = some suffix9977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9977
  | decide +kernel

theorem ok_root_3_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_4.r suffix9977 = some suffix9979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_4.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9979
  | decide +kernel

theorem ok_root_3_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_4.l suffix9979 = some suffix9980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_4.l ([4485593162879093246] ++ tail) = some tail from by
      intro tail
      rfl) suffix9980
  | decide +kernel

theorem ok_root_3_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_4.r suffix9980 = some suffix10091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_4.r ([0, 17, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 0, 119, 119, 119, 119, 1059, 119, 1059, 1059, 119, 119, 119, 119, 1059, 1059, 0, 119, 1059, 119, 119, 1059, 1059, 119, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 119, 119, 119, 119, 119, 1059, 119, 119, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 17, 17, 0, 1059, 1059, 1059, 1059, 1059, 119, 1059, 1059, 17, 3931650779492260058, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 171, 1059, 1059, 1059, 17, 17, 17, 0, 119, 119, 119, 119, 119, 119, 1059, 119, 1059, 1059, 119, 119, 1059, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10091
  | decide +kernel

theorem ok_root_3_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_5.v).add T5_4.v) T1_1 T2_6 T3_3 T4_5 T5_4 suffix5590 = some suffix10091 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_3 T4_5 T5_4 suffix5591 = some suffix10091
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8630)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5698)
            · exact ok_root_3_5_4_b0
            · exact ok_root_3_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
            · exact ok_root_3_5_4_b2
            · exact ok_root_3_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_3_5_4_b4
            · exact ok_root_3_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
            · exact ok_root_3_5_4_b6
            · exact ok_root_3_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7783)
            · exact ok_root_3_5_4_b8
            · exact ok_root_3_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
            · exact ok_root_3_5_4_b10
            · exact ok_root_3_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
            · exact ok_root_3_5_4_b12
            · exact ok_root_3_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
            · exact ok_root_3_5_4_b14
            · exact ok_root_3_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
            · exact ok_root_3_5_4_b16
            · exact ok_root_3_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8785)
            · exact ok_root_3_5_4_b18
            · exact ok_root_3_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
            · exact ok_root_3_5_4_b20
            · exact ok_root_3_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9446)
            · exact ok_root_3_5_4_b22
            · exact ok_root_3_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9637)
            · exact ok_root_3_5_4_b24
            · exact ok_root_3_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
            · exact ok_root_3_5_4_b26
            · exact ok_root_3_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9977)
            · exact ok_root_3_5_4_b28
            · exact ok_root_3_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9980)
            · exact ok_root_3_5_4_b30
            · exact ok_root_3_5_4_b31

theorem ok_root_3_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_5.l suffix10092 = some suffix10109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_5.l ([0, 1749824384479213826, 13, 2397559879132571882, 2704134507265410662, 1912006747803121474, 13, 2451937325852243866, 13, 1217511223645690786, 1577676048423918442, 2054112270164372370, 1694105637512829698, 1415748772246673842, 2270109044518480722, 2009120013787708146, 1730860008590309794] ++ tail) = some tail from by
      intro tail
      rfl) suffix10109
  | decide +kernel

theorem ok_root_3_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_5.r suffix10109 = some suffix10109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10109
  | decide +kernel

theorem ok_root_3_5_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.l suffix10110 = some suffix10111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.l ([1390231305219397490] ++ tail) = some tail from by
      intro tail
      rfl) suffix10111
  | decide +kernel

theorem ok_root_3_5_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.r suffix10111 = some suffix10111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10111
  | decide +kernel

theorem ok_root_3_5_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.l suffix10111 = some suffix10112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.l ([1134287537506874666] ++ tail) = some tail from by
      intro tail
      rfl) suffix10112
  | decide +kernel

theorem ok_root_3_5_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.r suffix10112 = some suffix10112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10112
  | decide +kernel

theorem ok_root_3_5_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.l suffix10112 = some suffix10113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.l ([1750343353405888450] ++ tail) = some tail from by
      intro tail
      rfl) suffix10113
  | decide +kernel

theorem ok_root_3_5_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.r suffix10113 = some suffix10113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10113
  | decide +kernel

theorem ok_root_3_5_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.l suffix10113 = some suffix10114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.l ([1507998190803088786] ++ tail) = some tail from by
      intro tail
      rfl) suffix10114
  | decide +kernel

theorem ok_root_3_5_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.r suffix10114 = some suffix10114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10114
  | decide +kernel

theorem ok_root_3_5_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.l suffix10114 = some suffix10147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.l ([0, 1219486031183607282, 1088793655390500458, 1346088584070820922, 1174731793069241626, 1079, 1183360391309162106, 1454174923520996434, 1264803725436777770, 171, 1336614848884110578, 171, 1454166187767231326, 1079, 1426677993756947722, 1079, 1544238128716313470, 171, 772965477679847514, 171, 171, 1079, 917045481333225570, 171, 944559866054178554, 171, 171, 171, 171, 171, 1079, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix10147
  | decide +kernel

theorem ok_root_3_5_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.r suffix10147 = some suffix10148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.r ([1660420894951699738] ++ tail) = some tail from by
      intro tail
      rfl) suffix10148
  | decide +kernel

theorem ok_root_3_5_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.l suffix10148 = some suffix10181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.l ([0, 1490643971439850142, 1283161549204091846, 1715868426900861438, 1391556120983630462, 1589740712386097846, 1373251082330829790, 1805940402180297254, 1481654458768159382, 171, 1580671957953671622, 2157221551072014526, 1778918761739096350, 2094170675407909166, 1670761491063632358, 2229279119247847662, 1859983529186447694, 171, 953985257298720114, 1265420262933787366, 1080455808795276298, 1210910441119675570, 1053073193595565442, 1373524216002900734, 1166041750867801114, 171, 171, 171, 171, 171, 171, 171, 1472550588523737638] ++ tail) = some tail from by
      intro tail
      rfl) suffix10181
  | decide +kernel

theorem ok_root_3_5_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.r suffix10181 = some suffix10182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.r ([1480959096139018862] ++ tail) = some tail from by
      intro tail
      rfl) suffix10182
  | decide +kernel

theorem ok_root_3_5_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.l suffix10182 = some suffix10213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.l ([0, 1079, 13, 1553245259041862770, 1354875657812702530, 1079, 1643290794548786338, 1079, 1079, 1079, 1634292468897805214, 1079, 13, 1079, 1724338004413117382, 1059, 1052109489647229034, 1059, 1043621405507188490, 1059, 13, 1059, 1142665344192608034, 1079, 1079, 1059, 1282391436469204402, 1059, 1079, 1059, 1390433778316342738] ++ tail) = some tail from by
      intro tail
      rfl) suffix10213
  | decide +kernel

theorem ok_root_3_5_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.r suffix10213 = some suffix10214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.r ([1948475349117031826] ++ tail) = some tail from by
      intro tail
      rfl) suffix10214
  | decide +kernel

theorem ok_root_3_5_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.l suffix10214 = some suffix10245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.l ([0, 1688828648657777366, 1463331819364545518, 1896012368882389582, 5, 1778900581016924926, 1977077127748194934, 2175235434265342294, 1760833432004325894, 2301336696030400790, 1950055495888531830, 2256300167365562750, 1850905372953408046, 2373394255633084742, 2022113046909669790, 1059, 1152143537714754962, 1481628156203889430, 1265138483240891434, 1059, 5, 1059, 5, 1059, 1418040771004593134, 2004098914583228782, 1571647320888439358, 1059, 1526109509695566858, 1059, 1661719270410678878] ++ tail) = some tail from by
      intro tail
      rfl) suffix10245
  | decide +kernel

theorem ok_root_3_5_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.r suffix10245 = some suffix10246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.r ([1787098171495674590] ++ tail) = some tail from by
      intro tail
      rfl) suffix10246
  | decide +kernel

theorem ok_root_3_5_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.l suffix10246 = some suffix10247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.l ([592188174243740330] ++ tail) = some tail from by
      intro tail
      rfl) suffix10247
  | decide +kernel

theorem ok_root_3_5_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.r suffix10247 = some suffix10248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.r ([655537636139301306] ++ tail) = some tail from by
      intro tail
      rfl) suffix10248
  | decide +kernel

theorem ok_root_3_5_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.l suffix10248 = some suffix10249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.l ([295839681986164834] ++ tail) = some tail from by
      intro tail
      rfl) suffix10249
  | decide +kernel

theorem ok_root_3_5_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.r suffix10249 = some suffix10250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.r ([268835393267300394] ++ tail) = some tail from by
      intro tail
      rfl) suffix10250
  | decide +kernel

theorem ok_root_3_5_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.l suffix10250 = some suffix10251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.l ([1114412216800139938] ++ tail) = some tail from by
      intro tail
      rfl) suffix10251
  | decide +kernel

theorem ok_root_3_5_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.r suffix10251 = some suffix10251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10251
  | decide +kernel

theorem ok_root_3_5_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.l suffix10251 = some suffix10252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.l ([755039529039034546] ++ tail) = some tail from by
      intro tail
      rfl) suffix10252
  | decide +kernel

theorem ok_root_3_5_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.r suffix10252 = some suffix10253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.r ([647023215079585890] ++ tail) = some tail from by
      intro tail
      rfl) suffix10253
  | decide +kernel

theorem ok_root_3_5_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.l suffix10253 = some suffix10286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.l ([0, 171, 171, 171, 171, 171, 637145005730617970, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix10286
  | decide +kernel

theorem ok_root_3_5_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.r suffix10286 = some suffix10287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.r ([934461746251094042] ++ tail) = some tail from by
      intro tail
      rfl) suffix10287
  | decide +kernel

theorem ok_root_3_5_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.l suffix10287 = some suffix10320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.l ([0, 171, 171, 171, 171, 171, 171, 171, 827840667546809818, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix10320
  | decide +kernel

theorem ok_root_3_5_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.r suffix10320 = some suffix10321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.r ([701066814620169642] ++ tail) = some tail from by
      intro tail
      rfl) suffix10321
  | decide +kernel

theorem ok_root_3_5_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.l suffix10321 = some suffix10354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.l ([0, 1059, 781216213299370602, 1059, 1059, 1059, 1059, 1059, 1059, 171, 1079, 171, 171, 1059, 1059, 1059, 1059, 1059, 1059, 171, 1059, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix10354
  | decide +kernel

theorem ok_root_3_5_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.r suffix10354 = some suffix10355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.r ([1371117395916814410] ++ tail) = some tail from by
      intro tail
      rfl) suffix10355
  | decide +kernel

theorem ok_root_3_5_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.l suffix10355 = some suffix10388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.l ([0, 1059, 1059, 1059, 926919807742244330, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 1059, 171, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 171, 1059, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix10388
  | decide +kernel

theorem ok_root_3_5_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.r suffix10388 = some suffix10389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.r ([1088200288797455874] ++ tail) = some tail from by
      intro tail
      rfl) suffix10389
  | decide +kernel

theorem ok_root_3_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_5.r T5_5.l suffix10109 = some suffix10389 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_3.l T4_5.r T5_5.l suffix10110 = some suffix10389
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10112)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10111)
            · exact ok_root_3_5_5_b2_b0
            · exact ok_root_3_5_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10112)
            · exact ok_root_3_5_5_b2_b2
            · exact ok_root_3_5_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
            · exact ok_root_3_5_5_b2_b4
            · exact ok_root_3_5_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
            · exact ok_root_3_5_5_b2_b6
            · exact ok_root_3_5_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10147)
            · exact ok_root_3_5_5_b2_b8
            · exact ok_root_3_5_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10181)
            · exact ok_root_3_5_5_b2_b10
            · exact ok_root_3_5_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_3_5_5_b2_b12
            · exact ok_root_3_5_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10245)
            · exact ok_root_3_5_5_b2_b14
            · exact ok_root_3_5_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_3_5_5_b2_b16
            · exact ok_root_3_5_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10249)
            · exact ok_root_3_5_5_b2_b18
            · exact ok_root_3_5_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10251)
            · exact ok_root_3_5_5_b2_b20
            · exact ok_root_3_5_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_3_5_5_b2_b22
            · exact ok_root_3_5_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10286)
            · exact ok_root_3_5_5_b2_b24
            · exact ok_root_3_5_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10320)
            · exact ok_root_3_5_5_b2_b26
            · exact ok_root_3_5_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10354)
            · exact ok_root_3_5_5_b2_b28
            · exact ok_root_3_5_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10388)
            · exact ok_root_3_5_5_b2_b30
            · exact ok_root_3_5_5_b2_b31

theorem ok_root_3_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_5.r T5_5.r suffix10389 = some suffix10390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_5.r T5_5.r ([1696238586035713370] ++ tail) = some tail from by
      intro tail
      rfl) suffix10390
  | decide +kernel

theorem ok_root_3_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_5.l suffix10390 = some suffix10393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_5.l ([0, 2613899786611472314, 2297200856257436338] ++ tail) = some tail from by
      intro tail
      rfl) suffix10393
  | decide +kernel

theorem ok_root_3_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_5.r suffix10393 = some suffix10393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10393
  | decide +kernel

theorem ok_root_3_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_5.l suffix10393 = some suffix10485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_5.l ([0, 2038397807621568506, 1850148445239637498, 0, 2165981098692047494, 1059, 1059, 1059, 1479784328513492906, 1059, 1489451328739472890, 2200501006313756146, 0, 2319350489084006814, 1059, 5, 1059, 5, 1059, 1059, 1059, 5, 1059, 1059, 2093219637536748358, 2795667001350025982, 1542069463346109074, 1182687799078287618, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1749226250468685930, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1461805363350206034, 2369689458283469138, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1812848467974813346] ++ tail) = some tail from by
      intro tail
      rfl) suffix10485
  | decide +kernel

theorem ok_root_3_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_5.r suffix10485 = some suffix10486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_5.r ([2398342730803951154] ++ tail) = some tail from by
      intro tail
      rfl) suffix10486
  | decide +kernel

theorem ok_root_3_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_5.l suffix10486 = some suffix10509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_5.l ([0, 3117533365061265242, 3253226216683766810, 2380178799296017634, 3225382184280581970, 3370038331851080882, 2560129270260471106, 3734254668350367106, 4185129322788381014, 3208524557920202934, 4265776207173517766, 3361312607791583558, 2639220294872672834, 2558393030451472658, 1910577598458689570, 2738193933483223530, 2738246658577393946, 2171531204249245746, 3107489777152944354, 3305701049143854914, 2594791229018039850, 3260612284675712882, 2756630501584078426] ++ tail) = some tail from by
      intro tail
      rfl) suffix10509
  | decide +kernel

theorem ok_root_3_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_5.r suffix10509 = some suffix10510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_5.r ([3063987071203038290] ++ tail) = some tail from by
      intro tail
      rfl) suffix10510
  | decide +kernel

theorem ok_root_3_5_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.l suffix10511 = some suffix10544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.l ([0, 171, 1688124386931897038, 171, 1841818940653695182, 1079, 1079, 1079, 1940880488663085310, 171, 2264822865616252934, 171, 1, 1079, 2363901945698988038, 1079, 2481154676829409286, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix10544
  | decide +kernel

theorem ok_root_3_5_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.r suffix10544 = some suffix10545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.r ([2281961624392536262] ++ tail) = some tail from by
      intro tail
      rfl) suffix10545
  | decide +kernel

theorem ok_root_3_5_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.l suffix10545 = some suffix10574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.l ([0, 171, 1, 1, 1, 2625516747560783878, 2121192178909425742, 2661537091878432774, 1, 171, 1, 1, 1, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix10574
  | decide +kernel

theorem ok_root_3_5_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.r suffix10574 = some suffix10575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.r ([2228328593035374598] ++ tail) = some tail from by
      intro tail
      rfl) suffix10575
  | decide +kernel

theorem ok_root_3_5_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.l suffix10575 = some suffix10608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.l ([0, 1079, 1079, 1079, 2030926032734777646, 1079, 1079, 1079, 2120962772148679014, 1079, 1079, 1079, 2562245793909567494, 1079, 1079, 1079, 1079, 1079, 1079, 171, 1079, 1079, 1079, 1059, 1079, 1079, 1079, 171, 1079, 1079, 1079, 1079, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix10608
  | decide +kernel

theorem ok_root_3_5_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.r suffix10608 = some suffix10609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.r ([2533890524465353158] ++ tail) = some tail from by
      intro tail
      rfl) suffix10609
  | decide +kernel

theorem ok_root_3_5_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.l suffix10609 = some suffix10642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.l ([0, 2697618279017713670, 2202256929176924278, 2724640245930856454, 1, 2769711005795880966, 2274314475903111318, 2787725799224061974, 2391408559871463542, 3102617262564745222, 1, 1, 1, 1079, 2697451007477297158, 1, 1, 171, 1832697563787030878, 2598512990860021766, 2049134799426941038, 1059, 1940748710283571598, 1059, 2139206748949180566, 171, 171, 171, 1, 1079, 1079, 3147618349147062278, 2625358512417624070] ++ tail) = some tail from by
      intro tail
      rfl) suffix10642
  | decide +kernel

theorem ok_root_3_5_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.r suffix10642 = some suffix10643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.r ([2453464391958024198] ++ tail) = some tail from by
      intro tail
      rfl) suffix10643
  | decide +kernel

theorem ok_root_3_5_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.l suffix10643 = some suffix10644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.l ([3663882448290340870] ++ tail) = some tail from by
      intro tail
      rfl) suffix10644
  | decide +kernel

theorem ok_root_3_5_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.r suffix10644 = some suffix10645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.r ([2930094071977349126] ++ tail) = some tail from by
      intro tail
      rfl) suffix10645
  | decide +kernel

theorem ok_root_3_5_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.l suffix10645 = some suffix10646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.l ([3245611121744576518] ++ tail) = some tail from by
      intro tail
      rfl) suffix10646
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
