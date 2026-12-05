import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_02.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_9_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix10346 = some suffix10347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l ([2424980213691652466] ++ tail) = some tail from by
      intro tail
      rfl) suffix10347
  | decide +kernel

theorem ok_root_3_9_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix10347 = some suffix10348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r ([1785777466731317810] ++ tail) = some tail from by
      intro tail
      rfl) suffix10348
  | decide +kernel

theorem ok_root_3_9_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix10348 = some suffix10381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10381
  | decide +kernel

theorem ok_root_3_9_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix10381 = some suffix10382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r ([8769461416429042] ++ tail) = some tail from by
      intro tail
      rfl) suffix10382
  | decide +kernel

theorem ok_root_3_9_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix10382 = some suffix10415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l ([0, 123, 1019, 243, 243, 123, 123, 123, 123, 123, 1019, 243, 1019, 123, 123, 123, 123, 123, 123, 123, 243, 123, 123, 123, 123, 123, 1019, 243, 243, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10415
  | decide +kernel

theorem ok_root_3_9_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix10415 = some suffix10416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r ([1526684548145891526] ++ tail) = some tail from by
      intro tail
      rfl) suffix10416
  | decide +kernel

theorem ok_root_3_9_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix10416 = some suffix10449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10449
  | decide +kernel

theorem ok_root_3_9_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix10449 = some suffix10450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r ([188667396483883958] ++ tail) = some tail from by
      intro tail
      rfl) suffix10450
  | decide +kernel

theorem ok_root_3_9_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix10450 = some suffix10483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10483
  | decide +kernel

theorem ok_root_3_9_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix10483 = some suffix10484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r ([1219485934691284670] ++ tail) = some tail from by
      intro tail
      rfl) suffix10484
  | decide +kernel

theorem ok_root_3_9_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix10484 = some suffix10515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l ([0, 1019, 1019, 1019, 1019, 123, 123, 123, 123, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 123, 1019, 123, 123, 123, 123, 1019, 1019, 1019, 1019, 1019, 123, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix10515
  | decide +kernel

theorem ok_root_3_9_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix10515 = some suffix10516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r ([783625498187637742] ++ tail) = some tail from by
      intro tail
      rfl) suffix10516
  | decide +kernel

theorem ok_root_3_9_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix10516 = some suffix10545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l ([0, 1019, 1019, 1019, 1019, 123, 123, 123, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 243, 1019, 123, 123, 123, 123, 1019, 1019, 1019, 1019, 123, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix10545
  | decide +kernel

theorem ok_root_3_9_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix10545 = some suffix10557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r ([0, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix10557
  | decide +kernel

theorem ok_root_3_9_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix10557 = some suffix10558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l ([1810220795889184946] ++ tail) = some tail from by
      intro tail
      rfl) suffix10558
  | decide +kernel

theorem ok_root_3_9_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix10558 = some suffix10559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r ([756604587618484326] ++ tail) = some tail from by
      intro tail
      rfl) suffix10559
  | decide +kernel

theorem ok_root_3_9_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix10559 = some suffix10592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10592
  | decide +kernel

theorem ok_root_3_9_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix10592 = some suffix10593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r ([1633376840064853634] ++ tail) = some tail from by
      intro tail
      rfl) suffix10593
  | decide +kernel

theorem ok_root_3_9_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.l T4_9.r T5_1.l suffix10207 = some suffix10593 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.r T3_3.l T4_9.r T5_1.l suffix10208 = some suffix10593
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10348)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10340)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
            · exact ok_root_3_9_1_b10_b0
            · exact ok_root_3_9_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
            · exact ok_root_3_9_1_b10_b2
            · exact ok_root_3_9_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10305)
            · exact ok_root_3_9_1_b10_b4
            · exact ok_root_3_9_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
            · exact ok_root_3_9_1_b10_b6
            · exact ok_root_3_9_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
            · exact ok_root_3_9_1_b10_b8
            · exact ok_root_3_9_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10343)
            · exact ok_root_3_9_1_b10_b10
            · exact ok_root_3_9_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10345)
            · exact ok_root_3_9_1_b10_b12
            · exact ok_root_3_9_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10347)
            · exact ok_root_3_9_1_b10_b14
            · exact ok_root_3_9_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10484)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10381)
            · exact ok_root_3_9_1_b10_b16
            · exact ok_root_3_9_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10415)
            · exact ok_root_3_9_1_b10_b18
            · exact ok_root_3_9_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10449)
            · exact ok_root_3_9_1_b10_b20
            · exact ok_root_3_9_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10483)
            · exact ok_root_3_9_1_b10_b22
            · exact ok_root_3_9_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
            · exact ok_root_3_9_1_b10_b24
            · exact ok_root_3_9_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
            · exact ok_root_3_9_1_b10_b26
            · exact ok_root_3_9_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10558)
            · exact ok_root_3_9_1_b10_b28
            · exact ok_root_3_9_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10592)
            · exact ok_root_3_9_1_b10_b30
            · exact ok_root_3_9_1_b10_b31

theorem ok_root_3_9_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_9.r T5_1.r suffix10593 = some suffix10594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.l T4_9.r T5_1.r ([926931951974541098] ++ tail) = some tail from by
      intro tail
      rfl) suffix10594
  | decide +kernel

theorem ok_root_3_9_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_1.l suffix10594 = some suffix10601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_1.l ([0, 17653746896261126, 1318876486164901894, 1399791442454921222, 233949383285350406, 2003106254161731590, 1219885273465913350] ++ tail) = some tail from by
      intro tail
      rfl) suffix10601
  | decide +kernel

theorem ok_root_3_9_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_1.r suffix10601 = some suffix10602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_9.l T5_1.r ([134923173147865094] ++ tail) = some tail from by
      intro tail
      rfl) suffix10602
  | decide +kernel

theorem ok_root_3_9_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_1.l suffix10602 = some suffix10715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_1.l ([0, 872066648527533242, 358841009312384834, 1794099232155576602, 1051533334257576474, 1722041913121511266, 1858362929430778862, 980399123669767698, 2406834243154147370, 1749643408653994274, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 476607501641679430, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 0, 123, 123, 13, 123, 123, 123, 123, 123, 13, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1579456576948445190, 656593157104263470, 1893829610813874646, 1200627111994672306, 2210074156336189446, 1161303928842608646, 2785805505765519614, 1633254150096430114, 2191875246165762054, 1390635554704285702, 2623579386023481350, 1705162210947293886] ++ tail) = some tail from by
      intro tail
      rfl) suffix10715
  | decide +kernel

theorem ok_root_3_9_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_1.r suffix10715 = some suffix10716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.r.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.l T2_2.r T3_3.r T4_9.r T5_1.r ([1124800391237403558] ++ tail) = some tail from by
      intro tail
      rfl) suffix10716
  | decide +kernel

theorem ok_root_3_9_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_1.l suffix10716 = some suffix10719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_1.l ([0, 1089596991275966470, 1291889641390858246] ++ tail) = some tail from by
      intro tail
      rfl) suffix10719
  | decide +kernel

theorem ok_root_3_9_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_1.r suffix10719 = some suffix10719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_9.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10719
  | decide +kernel

theorem ok_root_3_9_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_1.l suffix10719 = some suffix10890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_1.l ([0, 359812628463227822, 1106376547666761650, 233712191109779726, 953166628978439586, 494072145677268850, 0, 123, 8980286733890214, 123, 116635849252148434, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123, 837641772280147974, 603437373166137582, 123, 123, 225100292415295982, 1019, 1193276317044125702, 1019, 123, 123, 123, 123, 8998247557460838, 0, 243, 323282591014721330, 243, 243, 123, 123, 123, 511884233837484314, 123, 1019, 243, 243, 123, 123, 123, 123, 630019475147592566, 521695761050637634, 243, 5, 123, 413706247376737402, 764520885250954674, 620331007484106482, 243, 504121055833494286, 243, 243, 123, 123, 123, 620643243192751426, 629606667415197530, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 98920861058978126, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 503294746479826506, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 737473233414583658, 1561433169209595282, 1363398455203992254, 1679287042008035334, 1787215614574596502, 1300677578440316090, 1814034450792964102, 0, 828450323256619022, 486124352840929726, 809996532118983278, 683711110171333746, 123, 369180399324139662, 684063040320049382, 557724815977354094, 123, 123, 123, 702156440281813454, 123, 123, 123, 123, 1161566822706229254, 954331390885769446, 1, 999367352791560198, 1643213938257682438, 1508159069751054342, 918487251690795094, 1, 1, 1607097463767797766, 1044473580244815878, 1053244066117980534] ++ tail) = some tail from by
      intro tail
      rfl) suffix10890
  | decide +kernel

theorem ok_root_3_9_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_1.r suffix10890 = some suffix10891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.l.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.l T4_9.r T5_1.r ([630055336794920394] ++ tail) = some tail from by
      intro tail
      rfl) suffix10891
  | decide +kernel

theorem ok_root_3_9_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_1.l suffix10891 = some suffix10892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_1.l ([1642638479997566982] ++ tail) = some tail from by
      intro tail
      rfl) suffix10892
  | decide +kernel

theorem ok_root_3_9_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_1.r suffix10892 = some suffix10892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_9.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10892
  | decide +kernel

theorem ok_root_3_9_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_1.l suffix10892 = some suffix10941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_1.l ([0, 494621798962388998, 1052069898803336182, 1124057123996910206, 1417603836446261254, 314847326626930694, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 863384906914415566, 1543515492656881670, 1606074044839182342, 953360142388691558, 1291305994705858566, 1, 1984718723022667782, 1192618099741487110, 2038585936347602950, 1426483939204456454] ++ tail) = some tail from by
      intro tail
      rfl) suffix10941
  | decide +kernel

theorem ok_root_3_9_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_1.r suffix10941 = some suffix10942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.l.v).add T3_3.r.v).add T4_9.r.v).add T5_1.r.v) T1_5.r T2_2.l T3_3.r T4_9.r T5_1.r ([836825103849709934] ++ tail) = some tail from by
      intro tail
      rfl) suffix10942
  | decide +kernel

theorem ok_root_3_9_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_1.l suffix10942 = some suffix10949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_1.l ([0, 1769332104377671686, 1868138857621504006, 1152471738452115462, 2246519755385520134, 2273321768525938694, 1760184622372855814] ++ tail) = some tail from by
      intro tail
      rfl) suffix10949
  | decide +kernel

theorem ok_root_3_9_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_1.r suffix10949 = some suffix10949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_9.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10949
  | decide +kernel

theorem ok_root_3_9_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix10950 = some suffix10977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l ([0, 123, 1019, 123, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123, 1019, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix10977
  | decide +kernel

theorem ok_root_3_9_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix10977 = some suffix10978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r ([774618352723312958] ++ tail) = some tail from by
      intro tail
      rfl) suffix10978
  | decide +kernel

theorem ok_root_3_9_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix10978 = some suffix11011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l ([0, 123, 1019, 243, 243, 123, 123, 123, 123, 123, 1019, 243, 243, 123, 123, 123, 123, 243, 1019, 243, 243, 123, 123, 123, 123, 243, 1019, 243, 243, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11011
  | decide +kernel

theorem ok_root_3_9_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix11011 = some suffix11029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r ([0, 1019, 1019, 123, 1019, 412998555729713466, 1019, 1019, 123, 1019, 1019, 1019, 1019, 1019, 467732065073239306, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix11029
  | decide +kernel

theorem ok_root_3_9_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix11029 = some suffix11062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11062
  | decide +kernel

theorem ok_root_3_9_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix11062 = some suffix11063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r ([1008453792596295686] ++ tail) = some tail from by
      intro tail
      rfl) suffix11063
  | decide +kernel

theorem ok_root_3_9_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix11063 = some suffix11096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11096
  | decide +kernel

theorem ok_root_3_9_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix11096 = some suffix11128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r ([0, 123, 134254766372247194, 123, 439967376927553746, 123, 123, 123, 123, 123, 123, 123, 1019, 123, 123, 123, 123, 123, 123, 305426736827397650, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11128
  | decide +kernel

theorem ok_root_3_9_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix11128 = some suffix11144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l ([0, 1019, 1019, 1019, 123, 123, 123, 123, 1019, 1019, 123, 1019, 1019, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11144
  | decide +kernel

theorem ok_root_3_9_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix11144 = some suffix11145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r ([1580603664314171398] ++ tail) = some tail from by
      intro tail
      rfl) suffix11145
  | decide +kernel

theorem ok_root_3_9_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix11145 = some suffix11174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l ([0, 1019, 1019, 243, 243, 123, 123, 123, 123, 1019, 1019, 1019, 1019, 123, 1019, 1019, 1019, 1019, 1019, 243, 243, 123, 123, 123, 123, 1019, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix11174
  | decide +kernel

theorem ok_root_3_9_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix11174 = some suffix11185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r ([0, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix11185
  | decide +kernel

theorem ok_root_3_9_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix11185 = some suffix11186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l ([2435381003362492422] ++ tail) = some tail from by
      intro tail
      rfl) suffix11186
  | decide +kernel

theorem ok_root_3_9_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix11186 = some suffix11187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r ([1787241627612545030] ++ tail) = some tail from by
      intro tail
      rfl) suffix11187
  | decide +kernel

theorem ok_root_3_9_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix11187 = some suffix11220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11220
  | decide +kernel

theorem ok_root_3_9_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix11220 = some suffix11252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.l T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r ([0, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 1019, 123, 1019, 123, 123, 123, 123, 123, 123, 1019, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11252
  | decide +kernel

theorem ok_root_3_9_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l suffix11252 = some suffix11253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.l ([2201440139980988422] ++ tail) = some tail from by
      intro tail
      rfl) suffix11253
  | decide +kernel

theorem ok_root_3_9_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r suffix11253 = some suffix11253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11253
  | decide +kernel

theorem ok_root_3_9_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l suffix11253 = some suffix11275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.l ([0, 1841468632200404998, 1220315627303604230, 243, 243, 123, 1346249256575275014, 243, 1044719750606999558, 1019, 243, 243, 123, 1019, 243, 1019, 1886504731695648774, 1976391894369239046, 1958412817762828294, 1382278208363737094, 2381548331162419206, 1913420844828442630] ++ tail) = some tail from by
      intro tail
      rfl) suffix11275
  | decide +kernel

theorem ok_root_3_9_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r suffix11275 = some suffix11276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.l T4_9.r.r T5_1.l.r ([1454653264246173702] ++ tail) = some tail from by
      intro tail
      rfl) suffix11276
  | decide +kernel

theorem ok_root_3_9_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l suffix11276 = some suffix11277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.l ([2237205260154036230] ++ tail) = some tail from by
      intro tail
      rfl) suffix11277
  | decide +kernel

theorem ok_root_3_9_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r suffix11277 = some suffix11278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.l T5_1.l.r ([1742126475946491910] ++ tail) = some tail from by
      intro tail
      rfl) suffix11278
  | decide +kernel

theorem ok_root_3_9_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l suffix11278 = some suffix11311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1, 1643249122579464198, 1411, 1508211803267330054, 123, 123, 123, 123, 123, 1, 1411, 1976348102781968390, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11311
  | decide +kernel

theorem ok_root_3_9_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r suffix11311 = some suffix11312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.l.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.l T3_3.l.r T4_9.r.r T5_1.l.r ([1733163768265822214] ++ tail) = some tail from by
      intro tail
      rfl) suffix11312
  | decide +kernel

theorem ok_root_3_9_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l suffix11312 = some suffix11313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.l ([2552562177200513030] ++ tail) = some tail from by
      intro tail
      rfl) suffix11313
  | decide +kernel

theorem ok_root_3_9_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r suffix11313 = some suffix11313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11313
  | decide +kernel

theorem ok_root_3_9_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l suffix11313 = some suffix11319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.l ([0, 243, 1019, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix11319
  | decide +kernel

theorem ok_root_3_9_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r suffix11319 = some suffix11320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.l.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.l T4_9.r.r T5_1.l.r ([2219771635401433094] ++ tail) = some tail from by
      intro tail
      rfl) suffix11320
  | decide +kernel

theorem ok_root_3_9_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l suffix11320 = some suffix11321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11321
  | decide +kernel

theorem ok_root_3_9_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r suffix11321 = some suffix11322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.l.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.l T5_1.l.r ([2156254970429513734] ++ tail) = some tail from by
      intro tail
      rfl) suffix11322
  | decide +kernel

theorem ok_root_3_9_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l suffix11322 = some suffix11344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.l.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 2696580101845491718, 2336468517498191878, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix11344
  | decide +kernel

theorem ok_root_3_9_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r suffix11344 = some suffix11345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_2.r.r.v).add T3_3.l.r.v).add T4_9.r.r.v).add T5_1.l.r.v) T1_5.r.r T2_2.r.r T3_3.l.r T4_9.r.r T5_1.l.r ([2282355974593077254] ++ tail) = some tail from by
      intro tail
      rfl) suffix11345
  | decide +kernel

theorem ok_root_3_9_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_9.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_9.r T5_1.l suffix10949 = some suffix11345 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_2.r T3_3.l T4_9.r T5_1.l suffix10950 = some suffix11345
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11252)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10977)
            · exact ok_root_3_9_1_b26_b0
            · exact ok_root_3_9_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11011)
            · exact ok_root_3_9_1_b26_b2
            · exact ok_root_3_9_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11062)
            · exact ok_root_3_9_1_b26_b4
            · exact ok_root_3_9_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11096)
            · exact ok_root_3_9_1_b26_b6
            · exact ok_root_3_9_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11144)
            · exact ok_root_3_9_1_b26_b8
            · exact ok_root_3_9_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11174)
            · exact ok_root_3_9_1_b26_b10
            · exact ok_root_3_9_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
            · exact ok_root_3_9_1_b26_b12
            · exact ok_root_3_9_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11220)
            · exact ok_root_3_9_1_b26_b14
            · exact ok_root_3_9_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11253)
            · exact ok_root_3_9_1_b26_b16
            · exact ok_root_3_9_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11275)
            · exact ok_root_3_9_1_b26_b18
            · exact ok_root_3_9_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11277)
            · exact ok_root_3_9_1_b26_b20
            · exact ok_root_3_9_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11311)
            · exact ok_root_3_9_1_b26_b22
            · exact ok_root_3_9_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11313)
            · exact ok_root_3_9_1_b26_b24
            · exact ok_root_3_9_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11319)
            · exact ok_root_3_9_1_b26_b26
            · exact ok_root_3_9_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11321)
            · exact ok_root_3_9_1_b26_b28
            · exact ok_root_3_9_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11344)
            · exact ok_root_3_9_1_b26_b30
            · exact ok_root_3_9_1_b26_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
