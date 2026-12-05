import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_02.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix9434 = some suffix9434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9434
  | decide +kernel

theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix9434 = some suffix9434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9434
  | decide +kernel

theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix9434 = some suffix9434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9434
  | decide +kernel

theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix9434 = some suffix9434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9434
  | decide +kernel

theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix9434 = some suffix9434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9434
  | decide +kernel

theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix9434 = some suffix9434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9434
  | decide +kernel

theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix9434 = some suffix9434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9434
  | decide +kernel

theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix9434 = some suffix9438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_8 ([0, 1787223595105613034, 2344997296890611626, 2191848821929096586] ++ tail) = some tail from by
      intro tail
      rfl) suffix9438
  | decide +kernel

theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.l T4_10.l T5_9.l suffix9439 = some suffix9520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.l T4_10.l T5_9.l ([0, 1355544958609650746, 1400096277206660626, 1841969679287514218, 0, 535, 535, 551, 535, 327, 327, 551, 327, 1814947498087281638, 535, 551, 535, 1796933211263767382, 327, 551, 327, 551, 535, 551, 535, 551, 936049920119404346, 551, 551, 535, 551, 1544731069515658602, 1409623304125207666, 1256245418178639258, 551, 551, 1283223958719558382, 1291702641511888058, 1670833245685396070, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 1044497474514842978, 908966904356402906, 551, 551, 5, 327, 551, 327, 5, 1238178397755012394, 551, 1454659317511713866, 5, 327, 1688847120686854934, 327, 2076155233297200006, 2517508837816677294, 1976847918761505254, 2418430002572595542, 1143911256076244714, 1116484115412023442, 1026633334534436258, 1017080018112608090, 1724752063776158890] ++ tail) = some tail from by
      intro tail
      rfl) suffix9520
  | decide +kernel

theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.l T4_10.l T5_9.r suffix9520 = some suffix9685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.l T4_10.l T5_9.r ([0, 1750448906480056346, 13, 0, 535, 535, 535, 535, 327, 535, 327, 535, 535, 535, 535, 535, 327, 535, 327, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 1408069781902235378, 1785598094892980426, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 773352762774648954, 754739972786756106, 595, 595, 327, 327, 327, 327, 1125165825733424786, 1016608466262816786, 327, 595, 327, 327, 327, 327, 0, 535, 1104657350254795798, 327, 595, 327, 942189114331470990, 327, 595, 327, 13, 327, 535, 327, 1226879062412737018, 327, 327, 880286608886725402, 595, 595, 726988299834211154, 843598105348185134, 595, 595, 13, 535, 595, 988909561265887554, 13, 327, 595, 2210357027773298194, 2634152788861932898, 2642126448133924770, 2039334591243654150, 2200641743667713682, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 1436354115947984114, 1327871540397602378, 595, 595, 327, 327, 327, 327, 327, 0, 1561671555883054722, 327, 595, 327, 1488905876893579194, 327, 327, 595, 327, 2039158669399889146, 595, 1237249655117395802, 327, 595, 1706349865132356850, 1480347277560691194, 13, 1070361382341114090, 1097391835900279154, 1587395730538379930, 2012348177213601754, 1787256173955642994, 2047519356018366530] ++ tail) = some tail from by
      intro tail
      rfl) suffix9685
  | decide +kernel

theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.l T4_10.r T5_9.l suffix9685 = some suffix9828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.l T4_10.r T5_9.l ([0, 2372779438873740746, 0, 551, 535, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 0, 551, 551, 551, 551, 551, 551, 551, 2300730881447224394, 0, 327, 327, 551, 551, 327, 327, 551, 327, 327, 327, 551, 327, 327, 327, 327, 327, 551, 551, 551, 551, 551, 327, 551, 551, 551, 551, 551, 551, 551, 327, 551, 551, 9, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 2913465948279956674, 9, 9, 2895487017610662574, 9, 9, 2380989071292242806, 9, 1661280868925511250, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 1625796794421785582, 1337565937435399330, 551, 551, 773973384575842322, 551, 551, 5, 5, 9, 873228905794762586, 9, 5, 9, 0, 551, 551, 551, 551, 551, 551, 551, 551, 9, 9, 2174945711848117562, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9828
  | decide +kernel

theorem ok_root_3_10_9_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l suffix9829 = some suffix9862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l ([0, 535, 535, 551, 535, 535, 535, 551, 551, 535, 535, 551, 535, 535, 535, 551, 595, 535, 535, 551, 595, 551, 535, 551, 551, 535, 535, 551, 595, 551, 535, 551, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix9862
  | decide +kernel

theorem ok_root_3_10_9_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r suffix9862 = some suffix9887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r ([0, 535, 535, 535, 535, 535, 595, 595, 535, 535, 535, 535, 535, 595, 535, 595, 535, 535, 595, 595, 535, 535, 535, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix9887
  | decide +kernel

theorem ok_root_3_10_9_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l suffix9887 = some suffix9911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l ([0, 551, 595, 551, 551, 551, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 551, 551, 551, 595, 551, 551, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix9911
  | decide +kernel

theorem ok_root_3_10_9_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r suffix9911 = some suffix9918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix9918
  | decide +kernel

theorem ok_root_3_10_9_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l suffix9918 = some suffix9951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l ([0, 327, 327, 327, 551, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 551, 595, 551, 551, 327, 327, 551, 595, 551, 595, 551, 595, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix9951
  | decide +kernel

theorem ok_root_3_10_9_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r suffix9951 = some suffix9984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r ([0, 595, 595, 595, 595, 327, 595, 327, 595, 327, 595, 595, 595, 327, 327, 327, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 327, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix9984
  | decide +kernel

theorem ok_root_3_10_9_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l suffix9984 = some suffix10017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l ([0, 551, 551, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 327, 327, 551, 595, 551, 551, 551, 551, 551, 551, 551, 595, 551, 551, 551, 595, 551, 595, 551, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10017
  | decide +kernel

theorem ok_root_3_10_9_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r suffix10017 = some suffix10046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10046
  | decide +kernel

theorem ok_root_3_10_9_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l suffix10046 = some suffix10047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l ([4610213085228759242] ++ tail) = some tail from by
      intro tail
      rfl) suffix10047
  | decide +kernel

theorem ok_root_3_10_9_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r suffix10047 = some suffix10054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r ([0, 535, 535, 535, 595, 535, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10054
  | decide +kernel

theorem ok_root_3_10_9_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l suffix10054 = some suffix10055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l ([4609686303269734778] ++ tail) = some tail from by
      intro tail
      rfl) suffix10055
  | decide +kernel

theorem ok_root_3_10_9_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r suffix10055 = some suffix10056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r ([4610139298150598930] ++ tail) = some tail from by
      intro tail
      rfl) suffix10056
  | decide +kernel

theorem ok_root_3_10_9_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l suffix10056 = some suffix10086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l ([0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 595, 327, 327, 327, 327, 595, 595, 595, 595, 327, 327, 327, 327, 595, 595, 327, 327, 595, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10086
  | decide +kernel

theorem ok_root_3_10_9_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r suffix10086 = some suffix10115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r ([0, 327, 595, 595, 595, 327, 327, 327, 327, 595, 595, 327, 327, 327, 595, 595, 595, 595, 595, 327, 595, 327, 595, 595, 595, 327, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10115
  | decide +kernel

theorem ok_root_3_10_9_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l suffix10115 = some suffix10129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l ([0, 595, 595, 327, 327, 595, 327, 551, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10129
  | decide +kernel

theorem ok_root_3_10_9_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r suffix10129 = some suffix10142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r ([0, 595, 595, 327, 595, 595, 595, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10142
  | decide +kernel

theorem ok_root_3_10_9_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l suffix10142 = some suffix10143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l ([2871225086817709922] ++ tail) = some tail from by
      intro tail
      rfl) suffix10143
  | decide +kernel

theorem ok_root_3_10_9_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r suffix10143 = some suffix10144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r ([3041732953054576582] ++ tail) = some tail from by
      intro tail
      rfl) suffix10144
  | decide +kernel

theorem ok_root_3_10_9_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l suffix10144 = some suffix10152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l ([0, 551, 551, 595, 551, 595, 551, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10152
  | decide +kernel

theorem ok_root_3_10_9_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r suffix10152 = some suffix10153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r ([2694727238429495294] ++ tail) = some tail from by
      intro tail
      rfl) suffix10153
  | decide +kernel

theorem ok_root_3_10_9_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l suffix10153 = some suffix10186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l ([0, 551, 595, 551, 595, 595, 595, 551, 595, 595, 595, 551, 595, 595, 595, 551, 595, 629334417243896242, 574648763981667170, 710526925289814474, 595, 593217813955475826, 999, 999, 595, 963115498088691698, 595, 595, 595, 5, 809372720557979978, 1089383799520753466, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10186
  | decide +kernel

theorem ok_root_3_10_9_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r suffix10186 = some suffix10208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r ([0, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 609859524978482334, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10208
  | decide +kernel

theorem ok_root_3_10_9_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l suffix10208 = some suffix10239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l ([0, 551, 551, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 551, 595, 9, 595, 2478476724308553026, 595, 9, 595, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10239
  | decide +kernel

theorem ok_root_3_10_9_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r suffix10239 = some suffix10259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10259
  | decide +kernel

theorem ok_root_3_10_9_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l suffix10259 = some suffix10260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l ([2382382217117317146] ++ tail) = some tail from by
      intro tail
      rfl) suffix10260
  | decide +kernel

theorem ok_root_3_10_9_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r suffix10260 = some suffix10261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r ([2489092021221915002] ++ tail) = some tail from by
      intro tail
      rfl) suffix10261
  | decide +kernel

theorem ok_root_3_10_9_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l suffix10261 = some suffix10262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l ([2777952944042723458] ++ tail) = some tail from by
      intro tail
      rfl) suffix10262
  | decide +kernel

theorem ok_root_3_10_9_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r suffix10262 = some suffix10263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r ([3318110593053723482] ++ tail) = some tail from by
      intro tail
      rfl) suffix10263
  | decide +kernel

theorem ok_root_3_10_9_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l suffix10263 = some suffix10264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l ([3353321804142737606] ++ tail) = some tail from by
      intro tail
      rfl) suffix10264
  | decide +kernel

theorem ok_root_3_10_9_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r suffix10264 = some suffix10265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r ([3663374836894788322] ++ tail) = some tail from by
      intro tail
      rfl) suffix10265
  | decide +kernel

theorem ok_root_3_10_9_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l suffix10265 = some suffix10266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l ([3812324795705530782] ++ tail) = some tail from by
      intro tail
      rfl) suffix10266
  | decide +kernel

theorem ok_root_3_10_9_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r suffix10266 = some suffix10272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10272
  | decide +kernel

theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.l T4_10.r T5_9.r suffix9828 = some suffix10272 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_3.l T4_10.r T5_9.r suffix9829 = some suffix10272
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10142)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
            · exact ok_root_3_10_9_b3_b0
            · exact ok_root_3_10_9_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
            · exact ok_root_3_10_9_b3_b2
            · exact ok_root_3_10_9_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
            · exact ok_root_3_10_9_b3_b4
            · exact ok_root_3_10_9_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10017)
            · exact ok_root_3_10_9_b3_b6
            · exact ok_root_3_10_9_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
            · exact ok_root_3_10_9_b3_b8
            · exact ok_root_3_10_9_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10055)
            · exact ok_root_3_10_9_b3_b10
            · exact ok_root_3_10_9_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10086)
            · exact ok_root_3_10_9_b3_b12
            · exact ok_root_3_10_9_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10129)
            · exact ok_root_3_10_9_b3_b14
            · exact ok_root_3_10_9_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10259)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_3_10_9_b3_b16
            · exact ok_root_3_10_9_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10152)
            · exact ok_root_3_10_9_b3_b18
            · exact ok_root_3_10_9_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10186)
            · exact ok_root_3_10_9_b3_b20
            · exact ok_root_3_10_9_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10239)
            · exact ok_root_3_10_9_b3_b22
            · exact ok_root_3_10_9_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10260)
            · exact ok_root_3_10_9_b3_b24
            · exact ok_root_3_10_9_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10262)
            · exact ok_root_3_10_9_b3_b26
            · exact ok_root_3_10_9_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10264)
            · exact ok_root_3_10_9_b3_b28
            · exact ok_root_3_10_9_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
            · exact ok_root_3_10_9_b3_b30
            · exact ok_root_3_10_9_b3_b31

theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.r T4_10.l T5_9.l suffix10272 = some suffix10308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.r T4_10.l T5_9.l ([0, 1201340906326717350, 1544512906232590550, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 5, 327, 5, 327, 5, 327, 327, 327, 327, 5, 327, 1668005908963128250, 2300985024142159878, 2192415200554651654, 926700647825274442, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix10308
  | decide +kernel

theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.r T4_10.l T5_9.r suffix10308 = some suffix10454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.r T4_10.l T5_9.r ([0, 1245606528023524810, 1442867126808172570, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 0, 327, 770665300683742478, 327, 327, 327, 779488074042703086, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 546642004767783818, 681195840088972438, 327, 725479770820173350, 357244538579844042, 327, 743309726262402566, 327, 943187470235458154, 327, 1014778871569619786, 327, 780829185416223386, 327, 327, 5, 1235227070506727250, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 5, 327, 327, 2252245659967026654, 1912996848474255998, 2029355424531920122, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 1579540818941662786, 327, 327, 2209896757536485438, 2307805275496641238, 970904654030305386, 1190559994190084770, 5, 969387165945428482, 1669837738263704866, 1831153060068243274, 5, 1650648847669524002] ++ tail) = some tail from by
      intro tail
      rfl) suffix10454
  | decide +kernel

theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.r T4_10.r T5_9.l suffix10454 = some suffix10568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.r T4_10.r T5_9.l ([0, 2183646362106811022, 0, 327, 327, 327, 327, 327, 327, 2814467158265446614, 327, 327, 327, 327, 327, 327, 327, 327, 327, 1589768323744895726, 327, 551, 551, 1517710832803058270, 327, 2076087384444023302, 999, 2022114008214450750, 327, 2418431221788889582, 327, 5, 327, 2391409701359300974, 327, 2615561162588701802, 0, 551, 551, 4087803908050473750, 3282498888495268214, 3265756238607344738, 4060632776855917302, 9, 327, 595, 327, 551, 551, 9, 551, 2589137531646403206, 999, 3327020536665203542, 9, 551, 9, 2859406242896994790, 9, 2012509864029909166, 2095426618150351614, 2725724505836401622, 2868500930653171718, 3147126488603009774, 2651791742112935942, 3165123574099615934, 1499142743945418010, 0, 5, 999, 1499696382527345662, 999, 5, 999, 5, 999, 5, 5, 9, 1733883357092803494, 5, 5, 1679840273241985806, 5, 5, 999, 999, 5, 5, 9, 0, 9, 551, 9, 9, 999, 9, 9, 9, 2202082466275177214, 9, 9, 9, 9, 1017485535146407418, 9, 9, 5, 1641019512159466970, 1804468859461547538, 2048862823705736030, 9, 1904642417647153550, 2417569479550710694] ++ tail) = some tail from by
      intro tail
      rfl) suffix10568
  | decide +kernel

theorem ok_root_3_10_9_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.l suffix10569 = some suffix10602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.l ([0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10602
  | decide +kernel

theorem ok_root_3_10_9_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.r suffix10602 = some suffix10635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.r ([0, 327, 327, 327, 595, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 595, 595, 595, 327, 17, 327, 595, 327, 327, 327, 595, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10635
  | decide +kernel

theorem ok_root_3_10_9_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.l suffix10635 = some suffix10668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.l ([0, 327, 327, 595, 595, 327, 327, 4212444547269318106, 595, 327, 327, 595, 595, 327, 327, 595, 595, 551, 595, 595, 595, 999, 595, 3566986780470380534, 595, 595, 327, 595, 595, 327, 327, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10668
  | decide +kernel

theorem ok_root_3_10_9_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.r suffix10668 = some suffix10700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 327, 595, 595, 327, 595, 595, 595, 327, 327, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 327, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10700
  | decide +kernel

theorem ok_root_3_10_9_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.l suffix10700 = some suffix10733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.l ([0, 327, 327, 327, 327, 327, 327, 3099364946151621190, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 999, 327, 5, 473622269269113642, 2130558063747265826, 999, 327, 327, 327, 327, 327, 327, 2518293924196381730, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10733
  | decide +kernel

theorem ok_root_3_10_9_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.r suffix10733 = some suffix10734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.r ([2985893216780814002] ++ tail) = some tail from by
      intro tail
      rfl) suffix10734
  | decide +kernel

theorem ok_root_3_10_9_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.l suffix10734 = some suffix10754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.l ([0, 3251607599085565118, 327, 17, 327, 327, 4428274282057102754, 327, 999, 999, 3211075210496534190, 999, 2829540393973507250, 999, 3333124742080099442, 327, 3747328785032705286, 4008211567269434990, 2972709542401405898, 3724978266086720294] ++ tail) = some tail from by
      intro tail
      rfl) suffix10754
  | decide +kernel

theorem ok_root_3_10_9_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.r suffix10754 = some suffix10767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.r ([0, 17, 327, 327, 595, 327, 999, 17, 327, 595, 595, 595, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10767
  | decide +kernel

theorem ok_root_3_10_9_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.l suffix10767 = some suffix10800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.l ([0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10800
  | decide +kernel

theorem ok_root_3_10_9_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.r suffix10800 = some suffix10833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.r ([0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10833
  | decide +kernel

theorem ok_root_3_10_9_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.l suffix10833 = some suffix10853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.l ([0, 327, 327, 595, 327, 327, 327, 327, 327, 327, 327, 595, 595, 327, 327, 595, 595, 595, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10853
  | decide +kernel

theorem ok_root_3_10_9_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.r suffix10853 = some suffix10875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.r ([0, 327, 327, 595, 327, 327, 327, 327, 327, 327, 327, 595, 595, 595, 327, 327, 595, 595, 327, 595, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10875
  | decide +kernel

theorem ok_root_3_10_9_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.l suffix10875 = some suffix10876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.l ([3297895316598026906] ++ tail) = some tail from by
      intro tail
      rfl) suffix10876
  | decide +kernel

theorem ok_root_3_10_9_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.r suffix10876 = some suffix10877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.r ([3959101280391001026] ++ tail) = some tail from by
      intro tail
      rfl) suffix10877
  | decide +kernel

theorem ok_root_3_10_9_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.l suffix10877 = some suffix10878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.l ([4607726982040166838] ++ tail) = some tail from by
      intro tail
      rfl) suffix10878
  | decide +kernel

theorem ok_root_3_10_9_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.r suffix10878 = some suffix10889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.r ([0, 327, 327, 327, 327, 595, 595, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix10889
  | decide +kernel

theorem ok_root_3_10_9_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.l suffix10889 = some suffix10921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.l ([0, 999, 595, 595, 595, 999, 999, 999, 999, 999, 595, 595, 595, 999, 327, 999, 595, 999, 999, 999, 999, 999, 999, 999, 999, 5, 5, 1062256811916130010, 595, 999, 999, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix10921
  | decide +kernel

theorem ok_root_3_10_9_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.r suffix10921 = some suffix10951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.r ([0, 595, 595, 595, 595, 999, 999, 595, 595, 595, 595, 595, 595, 999, 771140289178614966, 595, 595, 999, 595, 595, 999, 999, 999, 673472869321104090, 595, 595, 999, 672593260660407374, 999, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10951
  | decide +kernel

theorem ok_root_3_10_9_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.l suffix10951 = some suffix10984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.l ([0, 595, 595, 595, 595, 999, 595, 999, 595, 595, 595, 595, 595, 999, 595, 3342694246719703010, 595, 999, 595, 2644741264888077318, 595, 999, 999, 999, 999, 1283320603238987290, 595, 9, 595, 999, 999, 9, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix10984
  | decide +kernel

theorem ok_root_3_10_9_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.r suffix10984 = some suffix11017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.r ([0, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 999, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595] ++ tail) = some tail from by
      intro tail
      rfl) suffix11017
  | decide +kernel

theorem ok_root_3_10_9_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.l suffix11017 = some suffix11039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.l ([0, 999, 999, 999, 999, 5, 999, 999, 999, 5, 999, 999, 999, 5, 5, 5, 999, 999, 999, 999, 999, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix11039
  | decide +kernel

theorem ok_root_3_10_9_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.r suffix11039 = some suffix11063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.r ([0, 999, 999, 999, 999, 999, 999, 999, 572559693394623806, 999, 999, 5, 5, 999, 17, 999, 999, 999, 999, 5, 999, 999, 999, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix11063
  | decide +kernel

theorem ok_root_3_10_9_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.l suffix11063 = some suffix11092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.l ([0, 999, 999, 999, 999, 999, 999, 999, 999, 999, 3189172152553027230, 999, 2491294311979677086, 999, 3288551313887454666, 999, 999, 962312531274102914, 999, 5, 999, 999, 5, 999, 1823401762497197258, 999, 5, 999, 1272260307124746330] ++ tail) = some tail from by
      intro tail
      rfl) suffix11092
  | decide +kernel

theorem ok_root_3_10_9_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.r suffix11092 = some suffix11093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.r ([2954368031380732438] ++ tail) = some tail from by
      intro tail
      rfl) suffix11093
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
