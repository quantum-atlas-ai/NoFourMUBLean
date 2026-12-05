import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_10.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_8_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l suffix1432 = some suffix1465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l ([0, 187, 187, 187, 187, 31, 187, 187, 187, 31, 187, 187, 187, 31, 31, 31, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1465
  | decide +kernel

theorem ok_root_1_8_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r suffix1465 = some suffix1498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 4608278477077796410, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1498
  | decide +kernel

theorem ok_root_1_8_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l suffix1498 = some suffix1530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1530
  | decide +kernel

theorem ok_root_1_8_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r suffix1530 = some suffix1563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1563
  | decide +kernel

theorem ok_root_1_8_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.l suffix1048 = some suffix1563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.l suffix1049 = some suffix1563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_1_8_7_b2_b0
            · exact ok_root_1_8_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
            · exact ok_root_1_8_7_b2_b2
            · exact ok_root_1_8_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
            · exact ok_root_1_8_7_b2_b4
            · exact ok_root_1_8_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_1_8_7_b2_b6
            · exact ok_root_1_8_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_1_8_7_b2_b8
            · exact ok_root_1_8_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
            · exact ok_root_1_8_7_b2_b10
            · exact ok_root_1_8_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
            · exact ok_root_1_8_7_b2_b12
            · exact ok_root_1_8_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_1_8_7_b2_b14
            · exact ok_root_1_8_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_1_8_7_b2_b16
            · exact ok_root_1_8_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
            · exact ok_root_1_8_7_b2_b18
            · exact ok_root_1_8_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_1_8_7_b2_b20
            · exact ok_root_1_8_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_1_8_7_b2_b22
            · exact ok_root_1_8_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_1_8_7_b2_b24
            · exact ok_root_1_8_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_1_8_7_b2_b26
            · exact ok_root_1_8_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
            · exact ok_root_1_8_7_b2_b28
            · exact ok_root_1_8_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
            · exact ok_root_1_8_7_b2_b30
            · exact ok_root_1_8_7_b2_b31

theorem ok_root_1_8_7_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.l suffix1564 = some suffix1565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.l ([4537482185531259506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1565
  | decide +kernel

theorem ok_root_1_8_7_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.r suffix1565 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.r ([4041813547712789258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_1_8_7_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.l suffix1566 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.l ([4159690401843780426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_1_8_7_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.r suffix1567 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_1_8_7_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.l suffix1567 = some suffix1600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 715, 715, 567, 715, 567, 567, 567, 567, 567, 4608994868730476546, 567, 567, 567, 567, 567, 567, 715, 715, 4609399462769735978, 4609328948097366394, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1600
  | decide +kernel

theorem ok_root_1_8_7_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.r suffix1600 = some suffix1601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.r ([1131644614404800510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1601
  | decide +kernel

theorem ok_root_1_8_7_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.l suffix1601 = some suffix1633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.l ([0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 4241498051690143086, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 4609803807822502618, 4412085434474044290, 4421083674485726178, 567, 567, 567, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1633
  | decide +kernel

theorem ok_root_1_8_7_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.r suffix1633 = some suffix1643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.r ([0, 567, 567, 567, 567, 567, 4591727690733681458, 567, 3771826268006776078, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix1643
  | decide +kernel

theorem ok_root_1_8_7_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.l suffix1643 = some suffix1644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.l ([4420010363111062242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1644
  | decide +kernel

theorem ok_root_1_8_7_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.r suffix1644 = some suffix1644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1644
  | decide +kernel

theorem ok_root_1_8_7_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.l suffix1644 = some suffix1645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.l ([4429712453122694246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1645
  | decide +kernel

theorem ok_root_1_8_7_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.r suffix1645 = some suffix1645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1645
  | decide +kernel

theorem ok_root_1_8_7_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.l suffix1645 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.l ([0, 715, 715, 715, 715, 715, 715, 567, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_1_8_7_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.r suffix1678 = some suffix1679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.r ([3090151049963015558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1679
  | decide +kernel

theorem ok_root_1_8_7_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.l suffix1679 = some suffix1710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.l ([0, 1419, 4313041074756254814, 1419, 567, 567, 567, 567, 715, 715, 1419, 715, 715, 1419, 1419, 1419, 1419, 1419, 1419, 567, 567, 567, 567, 1419, 1419, 1419, 1419, 715, 715, 1419, 1419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1710
  | decide +kernel

theorem ok_root_1_8_7_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.r suffix1710 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.r ([0, 715, 715, 4528580538902231882, 1564087458555375614, 3798680739961797902, 3772776244895325902, 715, 1419] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_1_8_7_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.l suffix1719 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.l ([4608854234564180186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_1_8_7_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.r suffix1720 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_1_8_7_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.l suffix1720 = some suffix1721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.l ([4186131921798961618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1721
  | decide +kernel

theorem ok_root_1_8_7_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.r suffix1721 = some suffix1721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1721
  | decide +kernel

theorem ok_root_1_8_7_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.l suffix1721 = some suffix1752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.l ([0, 4608652250834302586, 9, 4609021583334627242, 4608933502246008818, 567, 567, 567, 567, 4608520283711207050, 4608414610436552402, 4608907199790856122, 4608819110112311306, 4103620717639288050, 3950427910025020794, 187, 567, 9, 4608608450749306490, 9, 9, 9, 4175792824094979266, 4013592817225975106, 4527081970215982458, 4608467687533188738, 4608370818941490890, 3896253185418216482, 9, 187, 4022468049315685746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1752
  | decide +kernel

theorem ok_root_1_8_7_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.r suffix1752 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.r ([0, 4608827820406585394, 9, 567, 4608704640769800266, 3779211933578069482, 4076686621243561794, 3806356328751990690, 9, 9, 3860268059626554850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_1_8_7_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.l suffix1763 = some suffix1795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.l ([0, 567, 4609338019084867874, 5, 5, 567, 567, 567, 567, 4609320504132802802, 4609250006631905594, 4546665881605773834, 4564636145106819682, 187, 567, 187, 567, 5, 4608872127171622866, 5, 567, 567, 567, 567, 4608845816143312802, 4608757743627859938, 5, 5, 187, 4392017961859765914, 187, 1509913606748118538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1795
  | decide +kernel

theorem ok_root_1_8_7_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.r suffix1795 = some suffix1796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.r ([1203623962803089406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1796
  | decide +kernel

theorem ok_root_1_8_7_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.l suffix1796 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.l ([4608317612794231138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_1_8_7_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.r suffix1797 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_1_8_7_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.l suffix1797 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.l ([4518984543021046442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_1_8_7_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.r suffix1798 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_1_8_7_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.l suffix1798 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.l ([0, 4608353132224419474, 4608251857004672738, 4608775224077834186, 4608678338306267162, 715, 715, 187, 715, 715, 715, 4608616868675680226, 4608511186811090994, 715, 715, 187, 715, 4463899668397340042, 4608304942691243658, 4608199277998134994, 3860083659500946506, 3769958830265926858, 187, 3995296917970208154, 17, 4608120216215066250, 17, 3814906951508812906, 17, 187, 3950093813109089722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_1_8_7_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.r suffix1829 = some suffix1830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.r ([3188624509852338626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1830
  | decide +kernel

theorem ok_root_1_8_7_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.l suffix1830 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.l ([0, 1419, 4609126818396797274, 1419, 1419, 187, 1419, 187, 1419, 1419, 1419, 1419, 1419, 187, 715, 187, 1419, 187, 4608616980411750386, 187, 4609030293360408850, 187, 4373827632900060874, 187, 1856017760857919486, 187, 4608449828924962826, 187, 4608898309040675114, 187, 4328598122580039410, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_1_8_7_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.r suffix1863 = some suffix1864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.r ([1955276305730740222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1864
  | decide +kernel

theorem ok_root_1_8_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.r suffix1563 = some suffix1864 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.r suffix1564 = some suffix1864
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
            · exact ok_root_1_8_7_b3_b0
            · exact ok_root_1_8_7_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_1_8_7_b3_b2
            · exact ok_root_1_8_7_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
            · exact ok_root_1_8_7_b3_b4
            · exact ok_root_1_8_7_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_1_8_7_b3_b6
            · exact ok_root_1_8_7_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
            · exact ok_root_1_8_7_b3_b8
            · exact ok_root_1_8_7_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
            · exact ok_root_1_8_7_b3_b10
            · exact ok_root_1_8_7_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_1_8_7_b3_b12
            · exact ok_root_1_8_7_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_1_8_7_b3_b14
            · exact ok_root_1_8_7_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_1_8_7_b3_b16
            · exact ok_root_1_8_7_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
            · exact ok_root_1_8_7_b3_b18
            · exact ok_root_1_8_7_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_1_8_7_b3_b20
            · exact ok_root_1_8_7_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_1_8_7_b3_b22
            · exact ok_root_1_8_7_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
            · exact ok_root_1_8_7_b3_b24
            · exact ok_root_1_8_7_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_1_8_7_b3_b26
            · exact ok_root_1_8_7_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_1_8_7_b3_b28
            · exact ok_root_1_8_7_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_1_8_7_b3_b30
            · exact ok_root_1_8_7_b3_b31

theorem ok_root_1_8_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l suffix1865 = some suffix1866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l ([2964602708786855942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1866
  | decide +kernel

theorem ok_root_1_8_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix1866 = some suffix1867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r ([2513473062719824014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1867
  | decide +kernel

theorem ok_root_1_8_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix1867 = some suffix1900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l ([0, 3405722178654609414, 715, 187, 567, 1883471303175884806, 1613026764680073222, 1415, 947, 31, 31, 31, 31, 31, 715, 31, 715, 3279445621846736902, 3234216094506131486, 187, 187, 1, 1982242597589020678, 187, 1576998087861448710, 31, 3216060949918433374, 31, 187, 31, 1973059510892376070, 31, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1900
  | decide +kernel

theorem ok_root_1_8_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix1900 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r ([0, 715, 715, 567, 567, 715, 715, 567, 567, 715, 715, 715, 567, 715, 715, 715, 567, 3099028880718332118, 715, 567, 567, 1774848419525005318, 1513367091254054918, 567, 567, 715, 715, 187, 715, 715, 715, 715, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_1_8_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix1933 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l ([1568531719046582278] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_1_8_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix1934 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r ([572475846523088926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_1_8_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix1935 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l ([0, 1, 365583199838924902, 158932205031059870, 5774590319989398, 1, 1, 6055824484758594, 599752753924730886, 392516828049436886, 158853040135156238, 5677859033027294, 32589488605622926, 5994363494454214, 5994277561472130, 1, 1, 383650392019267718, 1, 1, 923756660273229830, 563732804479692814, 401550441285923038, 1, 59646262101668502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_1_8_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix1960 = some suffix1993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r ([0, 212451964783423870, 68336733682397822, 567, 567, 5677721694671678, 5721590406648866, 6064534636410106, 6082049479423378, 715, 715, 715, 715, 5594193145549686, 5629282961159234, 6002987721520418, 6011715078223282, 635482432539127814, 428264090243166414, 203471213895348582, 567, 1, 77431928101270134, 5704127120069414, 5748004430377982, 626308159090192414, 715, 257408839110881718, 715, 230466380330168814, 113355189175448230, 5620598570955606, 5642494263809050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1993
  | decide +kernel

theorem ok_root_1_8_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix1993 = some suffix1994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l ([3009053842301755398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1994
  | decide +kernel

theorem ok_root_1_8_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix1994 = some suffix1995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r ([2549044454152507886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1995
  | decide +kernel

theorem ok_root_1_8_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix1995 = some suffix2028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l ([0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix2028
  | decide +kernel

theorem ok_root_1_8_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2028 = some suffix2061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r ([0, 715, 715, 31, 715, 715, 715, 715, 715, 31, 715, 31, 715, 31, 715, 31, 715, 715, 715, 187, 715, 715, 715, 715, 715, 31, 715, 31, 715, 31, 715, 31, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix2061
  | decide +kernel

theorem ok_root_1_8_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2061 = some suffix2062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l ([1496003723052756998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2062
  | decide +kernel

theorem ok_root_1_8_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2062 = some suffix2063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r ([761266305041953142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2063
  | decide +kernel

theorem ok_root_1_8_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2063 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l ([0, 31, 31, 31, 31, 1, 32519145597694678, 5950391568938002, 5941518149653690, 31, 31, 31, 31, 31, 59487975368528678, 31, 31, 31, 878536031987437574, 31, 31, 1, 1, 59575901922259678, 31, 31, 31, 31, 1, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

theorem ok_root_1_8_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2094 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r ([0, 715, 715, 715, 715, 5515071241253798, 715, 5941449413334346, 715, 715, 715, 31, 715, 5427144662381518, 715, 715, 715, 715, 715, 715, 715, 248384038987887150, 149278458856338134, 5532671992099718, 715, 715, 715, 31, 715, 257294515579122270, 715, 5435957910148014, 715] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_1_8_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l suffix2127 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l ([2973394609920983046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_1_8_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix2128 = some suffix2129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r ([2720445457874288646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2129
  | decide +kernel

theorem ok_root_1_8_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix2129 = some suffix2130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l ([2946487524549427206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2130
  | decide +kernel

theorem ok_root_1_8_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix2130 = some suffix2131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r ([2486276092850724918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2131
  | decide +kernel

theorem ok_root_1_8_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix2131 = some suffix2131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2131
  | decide +kernel

theorem ok_root_1_8_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix2131 = some suffix2131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2131
  | decide +kernel

theorem ok_root_1_8_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix2131 = some suffix2132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l ([1541457559430565894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2132
  | decide +kernel

theorem ok_root_1_8_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix2132 = some suffix2133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r ([590472910468911110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2133
  | decide +kernel

theorem ok_root_1_8_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix2133 = some suffix2134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l ([3008860551610286086] ++ tail) = some tail from by
      intro tail
      rfl) suffix2134
  | decide +kernel

theorem ok_root_1_8_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix2134 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r ([2684152717700350390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_1_8_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix2135 = some suffix2136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l ([2963807169275305990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2136
  | decide +kernel

theorem ok_root_1_8_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2136 = some suffix2137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r ([2476987289401352798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2137
  | decide +kernel

theorem ok_root_1_8_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2137 = some suffix2137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2137
  | decide +kernel

theorem ok_root_1_8_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2137 = some suffix2137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2137
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
