import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_01.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_3_10_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r suffix7380 = some suffix7413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r ([0, 67, 67, 6228517682928694, 67, 67, 67, 1303, 67, 67, 67, 1159, 67, 67, 67, 1159, 67, 67, 67, 1303, 67, 67, 67, 1159, 67, 67, 67, 1159, 67, 67, 67, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7413
  | decide +kernel

theorem ok_root_4_3_10_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l suffix7413 = some suffix7439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l ([0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix7439
  | decide +kernel

theorem ok_root_4_3_10_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r suffix7439 = some suffix7472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r ([0, 1159, 67, 1159, 1495200912835128990, 67, 67, 1159, 67, 1159, 17, 1159, 1585272879579188854, 1159, 1159, 1159, 1159, 1159, 67, 1159, 67, 67, 67, 67, 67, 1159, 17, 1159, 1900525231284170182, 1159, 67, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7472
  | decide +kernel

theorem ok_root_4_3_10_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l suffix7472 = some suffix7473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l ([1148424290965122350] ++ tail) = some tail from by
      intro tail
      rfl) suffix7473
  | decide +kernel

theorem ok_root_4_3_10_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r suffix7473 = some suffix7506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r ([0, 1148423569838223110, 1130409012490481486, 743099264274091974, 761210265188036558, 1159, 67, 148940386263523286, 167068919233970174, 17, 1252006193789210398, 923243257891704710, 887249439153565646, 1159, 1159, 337985983137021926, 356140904361385982, 1540237132354784830, 763, 1197963277366439638, 763, 1159, 67, 1159, 763, 17, 1621301788233690702, 1324064058300927654, 1288035098140356334, 1159, 1159, 1159, 797142322338533310] ++ tail) = some tail from by
      intro tail
      rfl) suffix7506
  | decide +kernel

theorem ok_root_4_3_10_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l suffix7506 = some suffix7539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l ([0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix7539
  | decide +kernel

theorem ok_root_4_3_10_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r suffix7539 = some suffix7572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7572
  | decide +kernel

theorem ok_root_4_3_10_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l suffix7572 = some suffix7602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l ([0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix7602
  | decide +kernel

theorem ok_root_4_3_10_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r suffix7602 = some suffix7635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r ([0, 1159, 67, 1159, 1159, 1159, 67, 1159, 67, 1159, 1159, 1159, 1159, 1159, 67, 1159, 1159, 67, 67, 1159, 67, 67, 67, 1159, 67, 1159, 67, 1159, 1159, 1159, 67, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7635
  | decide +kernel

theorem ok_root_4_3_10_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.l suffix7635 = some suffix7667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.l ([0, 1159, 1159, 17, 1990597713306561894, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 17, 17, 17, 2224785108552142094, 1159, 1159, 2233792496751856790, 1159, 17, 17, 17, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix7667
  | decide +kernel

theorem ok_root_4_3_10_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.r suffix7667 = some suffix7700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.l.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 67, 67, 67, 67, 2540037254216137918, 67, 2269821087671086366, 67, 67, 67, 67, 67, 17, 67, 2296842651067223302, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7700
  | decide +kernel

theorem ok_root_4_3_10_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.l suffix7700 = some suffix7733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.l ([0, 1648323978501819838, 1675345533341502934, 1315057400044056118, 1342078929122332246, 1414136823715622294, 1159, 905229748205301310, 923244043669098110, 17, 1756410309429136814, 17, 1450165311555718694, 1159, 1159, 1094380932487687694, 1103388028705148494, 17, 1954568942023863662, 17, 1657331169158213078, 1837475480569720078, 175, 1405129650213924238, 175, 17, 17, 17, 1738395953844170158, 17, 1159, 1540237621821582694, 1567259159481388438] ++ tail) = some tail from by
      intro tail
      rfl) suffix7733
  | decide +kernel

theorem ok_root_4_3_10_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.r suffix7733 = some suffix7766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.l.r ([0, 763, 67, 763, 763, 67, 67, 1303, 67, 763, 67, 763, 763, 67, 67, 1103387899906453142, 67, 175, 175, 175, 175, 175, 67, 175, 175, 763, 763, 763, 763, 1159, 67, 175, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7766
  | decide +kernel

theorem ok_root_4_3_10_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.l suffix7766 = some suffix7797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.l ([0, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix7797
  | decide +kernel

theorem ok_root_4_3_10_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.r suffix7797 = some suffix7830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.l.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7830
  | decide +kernel

theorem ok_root_4_3_10_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.l suffix7830 = some suffix7862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.l ([0, 1159, 1159, 4729622112542070, 1303, 1159, 1159, 1303, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1303, 175, 869201414975728830, 175, 1159, 1159, 175, 1159, 1159, 1130410141739633838, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix7862
  | decide +kernel

theorem ok_root_4_3_10_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r suffix7862 = some suffix7895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.l.r ([0, 67, 67, 1303, 67, 67, 67, 1159, 67, 67, 67, 1159, 67, 67, 67, 67, 67, 67, 67, 175, 67, 67, 67, 175, 67, 67, 67, 175, 67, 67, 67, 175, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7895
  | decide +kernel

theorem ok_root_4_3_10_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l suffix7895 = some suffix7909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.l ([0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 17, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix7909
  | decide +kernel

theorem ok_root_4_3_10_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r suffix7909 = some suffix7941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.l.r ([0, 1159, 67, 1159, 67, 67, 67, 67, 67, 1159, 17, 1159, 17, 1159, 67, 1159, 67, 17, 17, 17, 763, 1159, 67, 1159, 67, 17, 17, 17, 1159, 1159, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix7941
  | decide +kernel

theorem ok_root_4_3_10_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l suffix7941 = some suffix7942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.l ([1729389063617702934] ++ tail) = some tail from by
      intro tail
      rfl) suffix7942
  | decide +kernel

theorem ok_root_4_3_10_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r suffix7942 = some suffix7975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.l.r ([0, 1846482224683904430, 763, 1199, 763, 1159, 67, 1159, 67, 17, 763, 1199, 763, 1159, 67, 1159, 763, 17, 763, 763, 763, 1159, 67, 1199, 763, 17, 763, 1199, 763, 1159, 763, 1159, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix7975
  | decide +kernel

theorem ok_root_4_3_10_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l suffix7975 = some suffix8002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.l ([0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix8002
  | decide +kernel

theorem ok_root_4_3_10_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r suffix8002 = some suffix8035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.l.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8035
  | decide +kernel

theorem ok_root_4_3_10_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l suffix8035 = some suffix8068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.l ([0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix8068
  | decide +kernel

theorem ok_root_4_3_10_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r suffix8068 = some suffix8101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.l.r ([0, 67, 67, 1159, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67, 67, 67, 1159, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8101
  | decide +kernel

theorem ok_root_4_3_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.l suffix7183 = some suffix8101 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.l suffix7184 = some suffix8101
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7635)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7413)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7217)
            · exact ok_root_4_3_10_b24_b0
            · exact ok_root_4_3_10_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7251)
            · exact ok_root_4_3_10_b24_b2
            · exact ok_root_4_3_10_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
            · exact ok_root_4_3_10_b24_b4
            · exact ok_root_4_3_10_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7380)
            · exact ok_root_4_3_10_b24_b6
            · exact ok_root_4_3_10_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7439)
            · exact ok_root_4_3_10_b24_b8
            · exact ok_root_4_3_10_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
            · exact ok_root_4_3_10_b24_b10
            · exact ok_root_4_3_10_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7539)
            · exact ok_root_4_3_10_b24_b12
            · exact ok_root_4_3_10_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
            · exact ok_root_4_3_10_b24_b14
            · exact ok_root_4_3_10_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7895)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7667)
            · exact ok_root_4_3_10_b24_b16
            · exact ok_root_4_3_10_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7733)
            · exact ok_root_4_3_10_b24_b18
            · exact ok_root_4_3_10_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
            · exact ok_root_4_3_10_b24_b20
            · exact ok_root_4_3_10_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7862)
            · exact ok_root_4_3_10_b24_b22
            · exact ok_root_4_3_10_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7909)
            · exact ok_root_4_3_10_b24_b24
            · exact ok_root_4_3_10_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7942)
            · exact ok_root_4_3_10_b24_b26
            · exact ok_root_4_3_10_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8002)
            · exact ok_root_4_3_10_b24_b28
            · exact ok_root_4_3_10_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8068)
            · exact ok_root_4_3_10_b24_b30
            · exact ok_root_4_3_10_b24_b31

theorem ok_root_4_3_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l suffix8102 = some suffix8135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8135
  | decide +kernel

theorem ok_root_4_3_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r suffix8135 = some suffix8155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 1, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8155
  | decide +kernel

theorem ok_root_4_3_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l suffix8155 = some suffix8188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l ([0, 67, 67, 763, 763, 67, 67, 67, 67, 67, 67, 763, 763, 67, 67, 67, 67, 67, 67, 763, 763, 67, 67, 67, 67, 67, 67, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8188
  | decide +kernel

theorem ok_root_4_3_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r suffix8188 = some suffix8212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r ([0, 941450972946141126, 67, 509632564331171838, 158589167590424486, 1022498096743370686, 67, 67, 67, 67, 763, 763, 763, 67, 67, 67, 763, 67, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8212
  | decide +kernel

theorem ok_root_4_3_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l suffix8212 = some suffix8245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8245
  | decide +kernel

theorem ok_root_4_3_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r suffix8245 = some suffix8278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8278
  | decide +kernel

theorem ok_root_4_3_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l suffix8278 = some suffix8311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8311
  | decide +kernel

theorem ok_root_4_3_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r suffix8311 = some suffix8344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r ([0, 67, 67, 67, 258833840862715150, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8344
  | decide +kernel

theorem ok_root_4_3_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l suffix8344 = some suffix8373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 1567258326518025910, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 2170741354887941486, 1900525128255286774, 1900524999464996390, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8373
  | decide +kernel

theorem ok_root_4_3_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r suffix8373 = some suffix8383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8383
  | decide +kernel

theorem ok_root_4_3_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l suffix8383 = some suffix8412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l ([0, 1094380026576883614, 1085425423533641670, 779321257512046542, 67, 67, 230268649988128766, 67, 1206969991441018742, 761341880073801726, 67, 401343820210569214, 545714017515249542, 67, 67, 763, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 763, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8412
  | decide +kernel

theorem ok_root_4_3_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r suffix8412 = some suffix8413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r ([1504989619692285950] ++ tail) = some tail from by
      intro tail
      rfl) suffix8413
  | decide +kernel

theorem ok_root_4_3_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l suffix8413 = some suffix8446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8446
  | decide +kernel

theorem ok_root_4_3_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r suffix8446 = some suffix8470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8470
  | decide +kernel

theorem ok_root_4_3_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l suffix8470 = some suffix8503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 195299661114490294, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8503
  | decide +kernel

theorem ok_root_4_3_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r suffix8503 = some suffix8531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8531
  | decide +kernel

theorem ok_root_4_3_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l suffix8531 = some suffix8564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8564
  | decide +kernel

theorem ok_root_4_3_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r suffix8564 = some suffix8597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.l T5_10.r.r ([0, 67, 2531029668665949542, 67, 763, 67, 67, 67, 67, 67, 2522022392110263646, 67, 67, 67, 67, 67, 67, 67, 2819260396853656814, 67, 763, 67, 67, 67, 67, 67, 2801245929633176798, 67, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8597
  | decide +kernel

theorem ok_root_4_3_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l suffix8597 = some suffix8630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.l ([0, 67, 67, 763, 763, 67, 67, 67, 67, 67, 67, 763, 67, 67, 67, 67, 67, 67, 67, 175, 763, 67, 67, 67, 67, 67, 67, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8630
  | decide +kernel

theorem ok_root_4_3_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r suffix8630 = some suffix8663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.l T4_3.l.r T5_10.r.r ([0, 67, 763, 763, 763, 67, 67, 67, 67, 67, 763, 763, 763, 67, 67, 67, 67, 67, 763, 763, 763, 67, 67, 67, 67, 67, 763, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8663
  | decide +kernel

theorem ok_root_4_3_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l suffix8663 = some suffix8696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8696
  | decide +kernel

theorem ok_root_4_3_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r suffix8696 = some suffix8729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.l T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8729
  | decide +kernel

theorem ok_root_4_3_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l suffix8729 = some suffix8762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8762
  | decide +kernel

theorem ok_root_4_3_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r suffix8762 = some suffix8795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.l T3_4.l.r T4_3.l.r T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8795
  | decide +kernel

theorem ok_root_4_3_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l suffix8795 = some suffix8828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 2413936043885898990, 2440957581554093326, 763, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 17, 2657130655607958694, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8828
  | decide +kernel

theorem ok_root_4_3_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r suffix8828 = some suffix8851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.l T5_10.r.r ([0, 67, 67, 763, 67, 67, 67, 67, 763, 67, 67, 67, 67, 67, 763, 67, 67, 67, 67, 763, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8851
  | decide +kernel

theorem ok_root_4_3_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l suffix8851 = some suffix8884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.l ([0, 67, 67, 763, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 67, 67, 67, 67, 763, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8884
  | decide +kernel

theorem ok_root_4_3_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r suffix8884 = some suffix8915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.l T4_3.l.r T5_10.r.r ([0, 67, 763, 763, 763, 67, 67, 67, 67, 763, 763, 67, 67, 67, 67, 67, 763, 763, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8915
  | decide +kernel

theorem ok_root_4_3_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l suffix8915 = some suffix8948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8948
  | decide +kernel

theorem ok_root_4_3_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r suffix8948 = some suffix8981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.l T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix8981
  | decide +kernel

theorem ok_root_4_3_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l suffix8981 = some suffix9014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix9014
  | decide +kernel

theorem ok_root_4_3_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r suffix9014 = some suffix9047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.r.r T3_4.l.r T4_3.l.r T5_10.r.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix9047
  | decide +kernel

theorem ok_root_4_3_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.r suffix8101 = some suffix9047 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_4.l T4_3.l T5_10.r suffix8102 = some suffix9047
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8531)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
            · exact ok_root_4_3_10_b25_b0
            · exact ok_root_4_3_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8188)
            · exact ok_root_4_3_10_b25_b2
            · exact ok_root_4_3_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
            · exact ok_root_4_3_10_b25_b4
            · exact ok_root_4_3_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8311)
            · exact ok_root_4_3_10_b25_b6
            · exact ok_root_4_3_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8373)
            · exact ok_root_4_3_10_b25_b8
            · exact ok_root_4_3_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8412)
            · exact ok_root_4_3_10_b25_b10
            · exact ok_root_4_3_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8446)
            · exact ok_root_4_3_10_b25_b12
            · exact ok_root_4_3_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
            · exact ok_root_4_3_10_b25_b14
            · exact ok_root_4_3_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8795)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
            · exact ok_root_4_3_10_b25_b16
            · exact ok_root_4_3_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8630)
            · exact ok_root_4_3_10_b25_b18
            · exact ok_root_4_3_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8696)
            · exact ok_root_4_3_10_b25_b20
            · exact ok_root_4_3_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8762)
            · exact ok_root_4_3_10_b25_b22
            · exact ok_root_4_3_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8828)
            · exact ok_root_4_3_10_b25_b24
            · exact ok_root_4_3_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
            · exact ok_root_4_3_10_b25_b26
            · exact ok_root_4_3_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_4_3_10_b25_b28
            · exact ok_root_4_3_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9014)
            · exact ok_root_4_3_10_b25_b30
            · exact ok_root_4_3_10_b25_b31

theorem ok_root_4_3_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.l T4_3.r T5_10.l suffix9047 = some suffix9220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_1.r T3_4.l T4_3.r T5_10.l ([0, 4773585355754966, 4957745030651558, 6194351037618626, 6501707411872346, 418840679287852550, 247738326427295622, 5859807516678730, 6316486939327242, 6712113615477354, 761114938019663054, 0, 968279782303469350, 763, 763, 337845894188347262, 763, 4957448761868078, 5010010605240182, 1094380571836264174, 763, 662034664212967326, 763, 499905086259654518, 763, 112920634445602654, 763, 1351086094008938102, 175, 9, 763, 175, 175, 328812349604237150, 175, 763, 763, 1094380623342325462, 763, 1112395150684024430, 175, 508912345627176766, 763, 4887410788908526, 5513169614551250, 0, 1303, 1303, 6043842863676430, 6122792960957518, 1303, 1303, 7178649790757034, 7301580302833890, 5406126480186718, 763, 5920560214752358, 6025881394461862, 1159, 67, 43198539030853818, 133402301099407586, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 5379772602834174, 175, 175, 67, 124149185028028394, 175, 6528087306680546, 1206971172104129662, 0, 1199, 763, 824164250756329310, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 1199, 763, 1199, 1199, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 481891160054279454, 409973637927558686, 0, 4852260609023406, 5001583695125966, 5617163867561142, 6501664387201250, 1159, 5, 5, 1159, 1199, 1159, 5, 616999269050379606, 1199, 1199, 5947897371629674, 1159, 150854218058561570, 17, 1199, 1199, 68624338101729586, 1159, 1199, 0, 1159, 763, 1199, 5902555795889422, 1159, 67, 178271266136914122, 268492620374735082, 1159, 1159, 1199, 1199, 1159, 1159, 1199, 1199, 1199, 763, 1199, 763, 1159, 67, 1199, 1199, 1159, 763, 1199, 763, 1159, 1159, 1199, 1199, 5833453882701994, 132452529844779290] ++ tail) = some tail from by
      intro tail
      rfl) suffix9220
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
