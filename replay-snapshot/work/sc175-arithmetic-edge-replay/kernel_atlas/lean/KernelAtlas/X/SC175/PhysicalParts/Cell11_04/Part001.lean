import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_1_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.l suffix1127 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.l ([3155167369562499202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_1_1_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.r suffix1128 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.r ([3344107447251814874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_1_1_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.l suffix1129 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.l ([0, 235, 235, 235, 235, 819, 819, 819, 235, 235, 235, 235, 819, 819, 819, 235, 235, 235, 235, 819, 819, 819, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_1_1_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.r suffix1155 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.r ([0, 235, 819, 235, 235, 819, 819, 819, 819, 235, 235, 235, 235, 819, 819, 819, 819, 235, 235, 235, 235, 819, 819, 819, 819, 235, 235, 235, 235, 819, 819, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_1_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_8.r suffix683 = some suffix1188 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.r T4_1.r T5_8.r suffix684 = some suffix1188
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_1_1_8_b7_b0
            · exact ok_root_1_1_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
            · exact ok_root_1_1_8_b7_b2
            · exact ok_root_1_1_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
            · exact ok_root_1_1_8_b7_b4
            · exact ok_root_1_1_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
            · exact ok_root_1_1_8_b7_b6
            · exact ok_root_1_1_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
            · exact ok_root_1_1_8_b7_b8
            · exact ok_root_1_1_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix867)
            · exact ok_root_1_1_8_b7_b10
            · exact ok_root_1_1_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_1_1_8_b7_b12
            · exact ok_root_1_1_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_1_1_8_b7_b14
            · exact ok_root_1_1_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_1_1_8_b7_b16
            · exact ok_root_1_1_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_1_1_8_b7_b18
            · exact ok_root_1_1_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_1_1_8_b7_b20
            · exact ok_root_1_1_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_1_1_8_b7_b22
            · exact ok_root_1_1_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_1_1_8_b7_b24
            · exact ok_root_1_1_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_1_1_8_b7_b26
            · exact ok_root_1_1_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
            · exact ok_root_1_1_8_b7_b28
            · exact ok_root_1_1_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_1_1_8_b7_b30
            · exact ok_root_1_1_8_b7_b31

theorem ok_root_1_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_8.l suffix1188 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_1_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_8.r suffix1188 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_8.r ([1336836593645788622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_1_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_8.l suffix1189 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_8.l ([0, 8628511044630050, 567452199534818022, 261206849582986442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_1_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_8.r suffix1193 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_8.r ([0, 521563561231653210, 5, 296471850148436034, 665322756404943394, 603392889078159338, 0, 819, 5, 819, 819, 235, 5, 235, 235, 5, 819, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 235, 235, 59, 59, 235, 235, 59, 59, 235, 235, 59, 235, 59, 59, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 235, 235, 59, 59, 59, 235, 59, 59, 235, 5, 59, 59, 235, 235, 59, 59, 5, 981783322260976374, 0, 59, 59, 59, 59, 59, 59, 5, 59, 59, 5, 224334593082268298, 584248703238282210, 8206083600464258, 386081832845712194, 234184967930837498, 1896011829260549234, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 235, 235, 235, 235, 235, 235, 59, 59, 235, 235, 235, 235, 235, 235, 59, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 701540274655992170, 1053426631957289450, 792631545432552554, 1909426074178033766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_1_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_8.l suffix1350 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_1_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_8.r suffix1350 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_1_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_8.l suffix1351 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_8.l ([0, 2238092029825335302, 2246922388256277086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_1_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_8.r suffix1354 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_8.r ([0, 2409421530222773506, 0, 819, 819, 235, 819, 819, 819, 0, 59, 59, 59, 819, 59, 59, 59, 59, 235, 235, 59, 59, 235, 235, 59, 235, 235, 59, 59, 0, 59, 59, 59, 59, 819, 819, 59, 59, 59, 59, 59, 59, 819, 819, 59, 59, 235, 235, 59, 59, 235, 235, 59, 59, 235, 235, 59, 59, 235, 819, 59, 59, 3461579269781415842, 3461816764939019274, 0, 819, 819, 59, 59, 819, 819, 59, 59, 819, 819, 235, 819, 819, 819, 819, 819, 59, 819, 2409290491361951750, 0, 59, 59, 59, 59, 819, 59, 59, 59, 59, 59, 3484396335726912546, 2390544994246100882, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 235, 235, 59, 59, 235, 235, 235, 235, 235, 235, 59, 59, 235, 235, 235, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 3263253760644491346, 3263403294678918618, 0, 235, 235, 235, 235, 819, 235, 819, 235, 235, 235, 235, 819, 819, 235, 235, 235, 235, 819, 235, 235, 235, 235, 235, 235, 235, 235, 2481311879077519766, 0, 235, 235, 59, 235, 235, 235, 1841969184994877542, 819, 235, 235, 235, 235, 235, 235, 235, 235, 3299484868247545314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_1_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_8.l suffix1567 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_8.l ([7966428033789862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_1_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_8.r suffix1568 = some suffix1569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_8.r ([530265168740921342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1569
  | decide +kernel

theorem ok_root_1_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_8.l suffix1569 = some suffix1573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_8.l ([0, 21, 21, 8107879279176346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1573
  | decide +kernel

theorem ok_root_1_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_8.r suffix1573 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_8.r ([0, 7453673328885190, 7233976951783310, 21, 7023042518154974, 7531940375658486, 727588953822195710, 7286036351815342, 0, 235, 235, 235, 235, 1, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 7752616272846070, 7559303913324254, 7629629892918278, 7374783528590830, 8125101799800502, 565977924936335358, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 1, 21, 673184946958249982, 7277652969160350, 826992536643997694, 7742222880517766, 484517101601566718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_1_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_8.l suffix1665 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_8.l ([1651448879304273206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_1_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_8.r suffix1666 = some suffix1667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_8.r ([2011622500108291502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1667
  | decide +kernel

theorem ok_root_1_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_8.l suffix1667 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_8.l ([0, 1327216094613917118, 782333316495232542, 2884749081965365586, 1867771195880220858, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_1_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_8.r suffix1673 = some suffix1800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_8.r ([0, 1633109025025806262, 2127933778619125758, 1344623794146783230, 0, 235, 1, 235, 1, 3342590918731767806, 3315393596658827262, 3360245248498524158, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 1, 235, 235, 13, 3217698794287139730, 3082669970731043370, 3361541303454317418, 2164727295697496922, 2371558626551926166, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 13, 13, 3136950661148420186, 0, 235, 235, 235, 235, 235, 13, 235, 235, 235, 235, 235, 819, 235, 235, 235, 235, 235, 235, 13, 13, 235, 235, 235, 235, 2217934861701222326, 1749736422818524814, 2127467285494509566, 3199446901626788618, 13, 2200421841383115514, 2371180394896100590, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1800
  | decide +kernel

theorem ok_root_1_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_8.l suffix1800 = some suffix1800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1800
  | decide +kernel

theorem ok_root_1_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_8.r suffix1800 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_8.r ([1160843278183677950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_1_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_8.l suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_1_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_8.r suffix1801 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_8.r ([0, 359059689696140550, 124837655488765038, 359660573161430918, 8714458105354738, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 576185551816759786, 80102810171277310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_1_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_8.l suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_1_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_8.r suffix1835 = some suffix1836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_8.r ([2551869737791441874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1836
  | decide +kernel

theorem ok_root_1_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_8.l suffix1836 = some suffix1837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_8.l ([1143910151353099954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1837
  | decide +kernel

theorem ok_root_1_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_8.r suffix1837 = some suffix1880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_8.r ([0, 2524962489345632970, 1026697577562360018, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 13, 13, 3236047445153343506, 1945387921117763774, 13, 13, 2515665019231046250, 13, 2588021680683264154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1880
  | decide +kernel

theorem ok_root_1_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_1.v).add T5_8.v) T1_11 T2_4 T3_1 T4_1 T5_8 suffix54 = some suffix1880 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_4 T3_1 T4_1 T5_8 suffix55 = some suffix1880
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix60)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_1_1_8_b0
            · exact ok_root_1_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix181)
            · exact ok_root_1_1_8_b2
            · exact ok_root_1_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_1_1_8_b4
            · exact ok_root_1_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
            · exact ok_root_1_1_8_b6
            · exact ok_root_1_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_1_1_8_b8
            · exact ok_root_1_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
            · exact ok_root_1_1_8_b10
            · exact ok_root_1_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_1_1_8_b12
            · exact ok_root_1_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_1_1_8_b14
            · exact ok_root_1_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1568)
            · exact ok_root_1_1_8_b16
            · exact ok_root_1_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_1_1_8_b18
            · exact ok_root_1_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_1_1_8_b20
            · exact ok_root_1_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
            · exact ok_root_1_1_8_b22
            · exact ok_root_1_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
            · exact ok_root_1_1_8_b24
            · exact ok_root_1_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_1_1_8_b26
            · exact ok_root_1_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_1_1_8_b28
            · exact ok_root_1_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_1_1_8_b30
            · exact ok_root_1_1_8_b31

theorem ok_root_1_1_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_9.l suffix1881 = some suffix1882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_9.l ([2547337021136678910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1882
  | decide +kernel

theorem ok_root_1_1_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_9.r suffix1882 = some suffix1882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1882
  | decide +kernel

theorem ok_root_1_1_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_9.l suffix1882 = some suffix1967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_9.l ([0, 727476317783744510, 745200599842578270, 1587372750225330174, 1514937327830593534, 916943818429832710, 745622692559855102, 1163903406713085862, 3016138202890424318, 0, 934131881967320798, 1217471604285112318, 961091907088883342, 1226408460573958086, 819, 1467, 59, 1467, 1467, 1467, 59, 1467, 819, 1467, 59, 1467, 808031092459642670, 1140936730280083454, 834991117589602006, 1113818461375234046, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 819, 1467, 59, 1467, 1983179618966691838, 1, 465950837383290878, 1416209159968428030, 1334784083293900798, 637694090237976302, 430335379862724350, 970213155164790782, 2335641287523164158, 1857447428279435262, 0, 235, 1, 235, 1032779987742834686, 235, 1766663609004699646, 235, 1730529379128569854, 235, 825975122317049774, 235, 852935147438628686, 235, 1467, 235, 1467, 235, 235, 1, 235, 1, 235, 1, 235, 1, 235, 735823964991258542, 235, 1514699490388406270, 235, 235, 1803017582581657598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1967
  | decide +kernel

theorem ok_root_1_1_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_9.r suffix1967 = some suffix1968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_9.r ([2442748773278482430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1968
  | decide +kernel

theorem ok_root_1_1_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_9.l suffix1968 = some suffix1969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_9.l ([2903582090540781566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1969
  | decide +kernel

theorem ok_root_1_1_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_9.r suffix1969 = some suffix1969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1969
  | decide +kernel

theorem ok_root_1_1_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_9.l suffix1969 = some suffix2069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_9.l ([0, 2803105827305819918, 2802719151400283830, 9, 3046756899696406526, 0, 819, 819, 1467, 819, 819, 9, 819, 1467, 59, 1467, 819, 59, 819, 819, 1467, 819, 1467, 819, 9, 819, 3644121807536135774, 819, 1467, 59, 1467, 819, 819, 819, 819, 3207875854657081102, 4392777655778950034, 2667909336799719422, 2667443521751306238, 4113009318590856702, 2912585141309407230, 3073136374499676158, 0, 235, 2721087070572646398, 235, 2675910508617666558, 819, 3734246241634303710, 235, 3725063266548014822, 235, 1467, 235, 1467, 235, 819, 235, 819, 235, 1, 235, 2621884776594010110, 235, 3851198823874764662, 235, 3833008671008571262, 235, 2694241008448876542, 235, 235, 235, 4310617920611442542, 235, 235, 3108664180696453118, 3636533559188069250, 0, 819, 819, 4418722195912367390, 819, 819, 819, 235, 819, 819, 819, 819, 235, 4598760292917181790, 819, 235, 4257168290276375370, 235, 819, 819, 819, 819, 4437167147713175062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2069
  | decide +kernel

theorem ok_root_1_1_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_9.r suffix2069 = some suffix2069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2069
  | decide +kernel

theorem ok_root_1_1_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_9.l suffix2069 = some suffix2070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_9.l ([1984858012002557494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2070
  | decide +kernel

theorem ok_root_1_1_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_9.r suffix2070 = some suffix2070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2070
  | decide +kernel

theorem ok_root_1_1_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_9.l suffix2070 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_9.l ([0, 5, 1016172509864664002, 5, 1444286375556816278, 0, 1467, 1467, 59, 1467, 819, 1467, 59, 59, 5, 59, 5, 1467, 1467, 59, 59, 1467, 1467, 59, 943, 819, 1467, 59, 1467, 5, 5, 59, 943, 1467, 1467, 59, 943, 3807875030189088290, 5, 0, 59, 5, 943, 5, 5, 59, 943, 5, 5, 5, 763926804388912310, 1132764619643821574, 1165036303859851118, 1758799099475623934, 0, 235, 682238158045191806, 235, 943, 235, 1467, 235, 943, 943, 943, 235, 943, 235, 1467, 235, 943, 235, 583141339739201246, 235, 943, 235, 1199808294068756478, 235, 235, 235, 943, 235, 943, 235, 2813418161867595626, 235, 235, 0, 5, 943, 1467, 1467, 1467, 5, 943, 1467, 943, 1467, 1, 943, 1667769066834591742, 943, 1, 5, 943, 943, 1379890680776056830, 943, 943, 5, 5, 5, 0, 943, 943, 943, 5, 5, 235, 943, 943, 943, 943, 943, 235, 943, 235, 943, 235, 943, 943, 943, 943, 0, 943, 943, 943, 5, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_1_1_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_9.r suffix2211 = some suffix2212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_9.r ([3654224740073136126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2212
  | decide +kernel

theorem ok_root_1_1_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_9.l suffix2212 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_9.l ([3146731915849420286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_1_1_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_9.r suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_1_1_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_9.l suffix2213 = some suffix2418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_9.l ([0, 3435204269439283198, 0, 819, 1467, 59, 59, 819, 59, 819, 819, 59, 59, 59, 59, 819, 1467, 59, 819, 819, 819, 59, 819, 819, 1467, 59, 59, 819, 819, 59, 819, 0, 1467, 1467, 1467, 1467, 1467, 1467, 0, 819, 819, 59, 819, 819, 819, 819, 819, 819, 819, 4518825668904393674, 0, 59, 59, 59, 819, 1467, 59, 1467, 59, 819, 1742890431060824510, 5, 819, 3988642236224274430, 4611532843708716702, 2930216086150123070, 3181679505758285822, 0, 235, 1467, 235, 235, 235, 819, 235, 819, 235, 1467, 59, 943, 235, 819, 235, 819, 235, 235, 235, 235, 235, 1467, 235, 235, 235, 1467, 235, 235, 235, 1467, 235, 235, 0, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 1467, 943, 1467, 1467, 1467, 1467, 3443169046901369298, 0, 819, 819, 235, 819, 819, 819, 819, 819, 235, 819, 819, 819, 235, 819, 235, 235, 819, 235, 819, 235, 819, 235, 235, 235, 819, 3969448087863303018, 2831585495871965994, 0, 2040126902484673738, 1467, 235, 943, 819, 1467, 235, 819, 1805940413611213318, 943, 819, 4435874501858695382, 235, 2480573006050520182, 235, 235, 235, 3492752623594801130, 235, 235, 235, 943, 235, 4007930996086385158, 0, 943, 1467, 1467, 943, 1467, 2713138607628349438, 943, 943, 3771430442128947842, 1467, 1467, 943, 943, 1467, 1467, 0, 819, 819, 819, 235, 819, 819, 819, 819, 3546874984170378714, 3681675109198522802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2418
  | decide +kernel

theorem ok_root_1_1_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_9.r suffix2418 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_9.r ([0, 3306778644132589566, 3334292428484349950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_1_1_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_9.l suffix2421 = some suffix2422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_9.l ([1246047246861787134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2422
  | decide +kernel

theorem ok_root_1_1_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_9.r suffix2422 = some suffix2422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2422
  | decide +kernel

theorem ok_root_1_1_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_9.l suffix2422 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_9.l ([0, 1, 1235686865925173246, 385457112177713142, 178072004958650366, 1, 1245405922085208062, 0, 235, 235, 235, 235, 1, 235, 1, 235, 1, 235, 1, 235, 235, 235, 235, 235, 235, 235, 1, 235, 1, 235, 235, 1694913170228015102, 1, 304066751950544894, 1, 1172952375297748990, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_1_1_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_9.r suffix2459 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_9.r ([2163260645306204158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_1_1_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_9.l suffix2460 = some suffix2461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_9.l ([2524821751085469286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2461
  | decide +kernel

theorem ok_root_1_1_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_9.r suffix2461 = some suffix2461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2461
  | decide +kernel

theorem ok_root_1_1_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_9.l suffix2461 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_9.l ([0, 2541781648423661566, 2541324599445434366, 3761842700168920366, 2704306200658579454, 2947008694696783870, 0, 235, 1, 235, 235, 235, 1, 235, 3949961227529568254, 235, 235, 235, 235, 235, 4220633717522677502, 235, 235, 235, 235, 1, 235, 235, 1, 235, 1, 235, 235, 235, 1, 235, 235, 2955532482464018430, 3388817987999812386, 3528165693641022194, 3932953097788513526, 1, 2650218853352959686, 2667784651110084534, 1, 3352560492889467578, 3635847464343419958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_1_1_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_9.r suffix2508 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_9.r ([3608588861219164158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_1_1_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_9.l suffix2509 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_9.l ([1777515515632517118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_1_1_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_9.r suffix2510 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_1_1_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_9.l suffix2510 = some suffix2581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_9.l ([0, 727967865130458630, 538702653736099262, 925537292502703854, 1151357735250796542, 1704676232622899198, 0, 235, 493051703508082502, 235, 235, 235, 235, 235, 235, 235, 5, 235, 943, 235, 745525154246827966, 235, 235, 235, 1, 235, 339806265389629374, 235, 1, 235, 235, 235, 529432001036426686, 235, 943, 235, 817529615311634430, 235, 235, 0, 1, 943, 1, 1577591547041435646, 1, 1, 943, 943, 1379872865344110590, 943, 943, 1, 1, 1, 943, 1, 943, 1, 836195062638451706, 5, 1246438794064830046, 5, 2002769985784519922, 1479751613374537558, 385509627237768942, 1317805593809649662, 1, 1042875374272946174, 1605201148192358398, 917521806645010270, 1515630267136794622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2581
  | decide +kernel

theorem ok_root_1_1_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_9.r suffix2581 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_9.r ([0, 2046114759221051390, 1938468078753177598, 1938397229199450110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_1_1_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_9.l suffix2585 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_9.l ([2803956967588826302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_1_1_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_9.r suffix2586 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_1_1_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_9.l suffix2586 = some suffix2713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_9.l ([0, 2731785024132123974, 3055507806823084030, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 1, 2694065129747730430, 1, 4292647331087048494, 4454381136243277822, 4021983688810356734, 2784580698191613950, 943, 2721086822068170750, 3933049854954290278, 1467, 1467, 1, 1, 1, 1, 4247417820984975134, 1, 2829607580704223230, 2685334423756296190, 1, 13, 235, 4310327529718652926, 13, 0, 235, 13, 235, 235, 819, 235, 819, 235, 13, 235, 235, 235, 235, 235, 13, 235, 235, 235, 235, 13, 235, 235, 235, 3645232895673461546, 2723103280763611962, 2965919428196888078, 0, 235, 2552203989569014714, 235, 235, 235, 13, 235, 235, 235, 943, 235, 235, 235, 2651001706369633074, 235, 235, 235, 13, 235, 235, 235, 235, 235, 235, 3722941980129435634, 3281101033596209226, 3451947548031027690, 13, 2929380457632075494, 2677381189117127870, 3000971867321462782, 13, 3451613296404048626, 2677803401925921474, 2884502791519079830, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2713
  | decide +kernel

theorem ok_root_1_1_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_9.r suffix2713 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_9.r ([0, 3171670174791127038, 3181134303226040318, 3744250514773928954, 1, 3109049823087284222, 3519123310315760546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
