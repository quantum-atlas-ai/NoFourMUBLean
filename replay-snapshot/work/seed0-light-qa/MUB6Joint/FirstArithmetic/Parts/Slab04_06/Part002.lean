import MUB6Joint.FirstArithmetic.Parts.Slab04_06.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix2568 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_4 ([0, 2165299875187531382, 5, 3308089667299056570, 0, 5, 5, 0, 5, 5, 5, 5, 9, 9, 3200660764453468554, 2355017928028165370, 3835518777026862302, 3453887379901782010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_7_3_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_3.l T5_5.l suffix2587 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_3.l T5_5.l ([0, 1, 1, 5, 1, 5, 1, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_7_3_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_3.l T5_5.r suffix2596 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_3.l T5_5.r ([0, 1, 1, 2307957054276378126, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_7_3_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_3.r T5_5.l suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.l T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_7_3_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_3.r T5_5.r suffix2601 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_7_3_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_3.l T5_5.l suffix2601 = some suffix2602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_3.l T5_5.l ([180010581451873406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2602
  | decide +kernel

theorem ok_root_7_3_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_3.l T5_5.r suffix2602 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_3.l T5_5.r ([7603717608877118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_7_3_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_3.r T5_5.l suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.l T3_7.r T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_7_3_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_3.r T5_5.r suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.l T3_7.r T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_7_3_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_3.l T5_5.l suffix2603 = some suffix2610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_3.l T5_5.l ([0, 5, 3389233564078841838, 5, 5, 9, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2610
  | decide +kernel

theorem ok_root_7_3_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_3.l T5_5.r suffix2610 = some suffix2624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_3.l T5_5.r ([0, 1, 1, 1, 1, 2695741490113552070, 2200090779131912190, 1, 9, 9, 1, 9, 9, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2624
  | decide +kernel

theorem ok_root_7_3_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_3.r T5_5.l suffix2624 = some suffix2624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.l T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2624
  | decide +kernel

theorem ok_root_7_3_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_3.r T5_5.r suffix2624 = some suffix2625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.l T4_3.r T5_5.r ([1840373318164811774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2625
  | decide +kernel

theorem ok_root_7_3_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_3.l T5_5.l suffix2625 = some suffix2627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_3.l T5_5.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2627
  | decide +kernel

theorem ok_root_7_3_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_3.l T5_5.r suffix2627 = some suffix2628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_3.l T5_5.r ([711567861588097678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2628
  | decide +kernel

theorem ok_root_7_3_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_3.r T5_5.l suffix2628 = some suffix2628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_4.l T2_6.r T3_7.r T4_3.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2628
  | decide +kernel

theorem ok_root_7_3_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_3.r T5_5.r suffix2628 = some suffix2628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_4.l T2_6.r T3_7.r T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2628
  | decide +kernel

theorem ok_root_7_3_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_3.l T5_5.l suffix2628 = some suffix2696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_3.l T5_5.l ([0, 1, 1, 2640800476651592918, 2253060286732836390, 3519098095264604038, 3126863299048996862, 3010666970774248638, 0, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 5, 5, 1, 1, 1, 1, 1, 1424986735443451886, 1077884546797723646, 1, 1, 2470075981483122686, 1, 1, 1, 2155326029047013086, 1722611510015958950, 1444020690046091262, 1, 1, 2828943375590547086, 2233791690043924310, 3315243773638971390, 3501020952698207814, 0, 1928047051331325950, 1, 1505078543339479038, 1112896588349550590, 996932389619003390, 1, 2694401630033030942, 2270522889538801662, 13, 1, 2379563278940381182, 1135, 1506480617621164030, 1163847084664885246, 1900937321023524174, 1558312506917916038, 9, 13, 2522222507548487062, 2577211282950581254, 2179904955864337950, 13, 1433393735007465142, 1740562116119924734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2696
  | decide +kernel

theorem ok_root_7_3_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_3.l T5_5.r suffix2696 = some suffix2759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_3.l T5_5.r ([0, 1, 1630961478288941054, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1280863369133449214, 879665122627682302, 1, 1, 1559308486281371646, 1, 1, 1711374742592958046, 2810401665110831102, 1, 0, 1, 1, 725235717857595390, 1, 1, 1, 1, 1, 1, 1, 1151, 887532584267247614, 1, 1, 1333071549688974614, 17, 1, 2161733008785886550, 17, 1, 1756409274586074526, 1477186797550628078, 887882422843387902, 1, 1540238058964422582, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2759
  | decide +kernel

theorem ok_root_7_3_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_3.r T5_5.l suffix2759 = some suffix2760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.l T4_3.r T5_5.l ([1318076954449899094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2760
  | decide +kernel

theorem ok_root_7_3_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_3.r T5_5.r suffix2760 = some suffix2761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.l T4_3.r T5_5.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2761
  | decide +kernel

theorem ok_root_7_3_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.r T4_3.l T5_5.l suffix2761 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.r T4_3.l T5_5.l ([0, 2091810232282913610, 1560051628571106414, 1070100417150458242, 88008423832033994, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1218278935767293534, 799136702437269262, 5, 313090535210500094, 934930666032733534, 511311195580407302, 5, 5, 1894469583889243438, 1515886135409122766, 5, 845113218824150910, 5, 1273035077969779886, 5, 5, 5, 1228015652258717270, 1903793752317630642, 8926744514136390, 5, 1965119246413962034, 1289012607143787522, 988630205143910354, 285585462273763498, 0, 1983870974844034606, 1506050331246141126, 9, 9, 979710202314341798, 9, 2813333603709934546, 2479917698096832062, 1507316100462493470, 2526048807809047378, 1958182637235346510, 774069474318884846, 9, 9, 9, 9, 9, 2632090107206797922, 2659850576684083362, 2344334720354904434, 9, 0, 1041731660372647742, 608977696294969206, 519929417700278270, 213359728729686014, 492864732916022830, 60079948153052798, 6950455310147462, 6625540766039734, 1135, 1135, 1043111662884356094, 682419763830046718, 1139, 1139, 377208251126800382, 16432814941872126, 1559077586621983846, 1189431153277316270, 9, 9, 9, 780026177608682418, 9, 9, 1139, 1167, 1497253370214165846, 852755036380253974, 1139, 1139, 826683219051736478, 330848168396377654, 1651536841604770974, 385831841502846974, 0, 9, 322818422092438558, 9, 9, 7975878441916858, 9, 2004098208233666834, 1400387842705726002, 279166783519202854, 1616789340011902730, 999796732328425426, 117090630228229034, 9, 9, 9, 9, 9, 9, 2363228727973668594, 1786706403606177650, 9, 9, 972544861131449378, 9, 0, 7048131364052078, 6626322349431854, 7276331239603550, 6951253587324166, 7417790123272730, 7004648486726234, 7478890177162162, 21, 1139, 1139, 8335873750031926, 7725154944220582, 45034333119092994, 8073579581782458, 8406705973672922, 7888148680817610, 9, 285057181296847482, 9, 9, 9, 6344469609834722, 9, 9, 1139, 1139, 196742659301764238, 7082164602129550, 1147, 1171, 7930824202324594, 7408126430800538, 324026085275855570, 7922096728025842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_7_3_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_3.l T5_5.r suffix2944 = some suffix3044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.l.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_3.l T5_5.r ([0, 573218558268415630, 21, 0, 5, 483999743102426774, 5, 5, 1042912160381935030, 1, 1, 5, 5, 5, 285357312955129822, 5835288014520238, 1, 21, 6591743239667398, 6336699441806854, 21, 1060697512890867342, 510880526018551670, 439508146843607038, 1, 844920786815819102, 322195723485453862, 250682701319773942, 7189494881279726, 366361078130876414, 313521534696382462, 214558027959769970, 21, 464247546212347142, 6054722341398858, 0, 248347176693858150, 4898062280584982, 5921930776465326, 1, 5773221795110358, 5610682893667646, 6370806088158734, 21, 1167, 203434651720417278, 330761319241072638, 6150766256463862, 1143, 6046256716291574, 6959980893372158, 6617268164197950, 869377027967380694, 644021536996609214, 9, 140224914071219750, 455459630808550386, 203012139028376590, 9, 5600993615973646, 1167, 842179645622422822, 438002371161698126, 86357193726627662, 1143, 176052036605848662, 6176296037748294, 5913005701008782, 4915859778555542, 6809519675526894, 6414468034727294, 0, 6327486964173818, 6116509496994754, 21, 6705744449014394, 1143, 6635697726200818, 7285719543143726, 6951699878046926, 7444852154235426, 7013929504139858, 7488184087825330, 5522189749070546, 5390523047160522, 9, 21, 6089691965303106, 5905171471313282, 21, 1143, 5711640429275762, 6686975819721790, 6397108334398466, 1143, 6327512600709314, 7021536281938610, 21, 6345112944896362, 7285143985179330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3044
  | decide +kernel

theorem ok_root_7_3_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.r T4_3.r T5_5.l suffix3044 = some suffix3045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.r T4_3.r T5_5.l ([8194032054455430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3045
  | decide +kernel

theorem ok_root_7_3_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_3.r T5_5.r suffix3045 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_3.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_3.r T5_5.r ([7425537176562402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_7_3_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_3.l T5_5.l suffix3046 = some suffix3112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_3.l T5_5.l ([0, 4024344848676175870, 3528492347091025918, 1, 3502262424239611166, 0, 5, 2633200650468466326, 1, 1, 5, 5, 5, 1, 5, 3476213505810505302, 1, 5, 5, 5, 3493368727674920958, 2965955776034160638, 1, 1, 2993843995194432998, 1135, 2084344972504514558, 1723666173125681150, 4404005868804038126, 4205610479936831350, 1, 4044228965412445406, 3692684882707750390, 2922832066401984286, 2535285544951365630, 2363115201890779134, 3943676204264271830, 3989394241343676278, 2895221061371928574, 3672113756317101878, 3502032502192909226, 0, 3298807568823913614, 3208216606796582582, 1, 3335408111897005334, 1135, 2263736118981029366, 1831161993882726398, 13, 3826159732685745190, 13, 3962134136727644866, 4115230135296699550, 13, 2669508685257526734, 3072695202015406986, 3127477269332183610, 3009855913581972330, 2154734934544436398, 13, 13, 3582692674562091434, 13, 2317708945497247118, 3673635479466527798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3112
  | decide +kernel

theorem ok_root_7_3_5_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.l suffix3113 = some suffix3114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.l ([3046194440307920894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3114
  | decide +kernel

theorem ok_root_7_3_5_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.r suffix3114 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_7_3_5_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.l suffix3115 = some suffix3116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3116
  | decide +kernel

theorem ok_root_7_3_5_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.r suffix3116 = some suffix3117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3117
  | decide +kernel

theorem ok_root_7_3_5_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.l suffix3117 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.l ([0, 1, 1, 1, 1, 2056687774685207942, 1687164181817597486, 1, 1, 3129181660046696254, 1, 1, 1, 2678804518061219078, 2327304136925650366, 5, 1, 2461087043414654974, 1, 1, 1, 1151, 1151, 1, 1, 3619584710978412542, 2965965275265028094, 1, 1, 3210413295722831630, 2597409742053810174, 2093449619182026750, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_7_3_5_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.r suffix3150 = some suffix3179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1885683389118291590, 1344926305073766246, 1, 1, 1, 1, 1, 1078131549129900030, 1, 1, 1, 1, 1, 1, 1, 1939242520232222718, 1326155167821373438, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3179
  | decide +kernel

theorem ok_root_7_3_5_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.l suffix3179 = some suffix3180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3180
  | decide +kernel

theorem ok_root_7_3_5_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.r suffix3180 = some suffix3181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3181
  | decide +kernel

theorem ok_root_7_3_5_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.l suffix3181 = some suffix3182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.l ([3308141814642126534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3182
  | decide +kernel

theorem ok_root_7_3_5_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.r suffix3182 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.r ([2884416954152578686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_7_3_5_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.l suffix3183 = some suffix3184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3184
  | decide +kernel

theorem ok_root_7_3_5_b25_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.r suffix3184 = some suffix3185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3185
  | decide +kernel

theorem ok_root_7_3_5_b25_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.l suffix3185 = some suffix3213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.l ([0, 9, 9, 1, 1, 9, 9, 9, 9, 9, 9, 9, 9, 3691849167754873762, 9, 3300659565000273718, 1, 3521108704316435242, 9, 2994890479491514046, 2553265492341735350, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3213
  | decide +kernel

theorem ok_root_7_3_5_b25_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.r suffix3213 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.r ([0, 9, 9, 1, 1, 9, 9, 1, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 9, 9, 2039380601325027326, 1, 9, 9, 9, 1, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_7_3_5_b25_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.l suffix3246 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.l ([2408358162594058238] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_7_3_5_b25_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.r suffix3247 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.r ([1903520246037999614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_7_3_5_b25_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.l suffix3248 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.l ([3270682971146768382] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_7_3_5_b25_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.r suffix3249 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.l T5_5.r.r ([2747791279837671422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_7_3_5_b25_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.l suffix3250 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_3_5_b25_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.r suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.l T4_3.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_7_3_5_b25_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.l suffix3252 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.l ([0, 2775242680330842110, 2207297315014766590, 1, 1, 1151, 1151, 1425407748980666366, 1, 3879771919291321950, 3451226816980127742, 1, 1, 1151, 1151, 2282049738215182334, 1786126786817978366, 2927775171629620502, 2494999303294090582, 1, 1, 1151, 1151, 1703882390879268478, 1122298292616065022, 3491811441473854234, 3441475799129513126, 13, 1, 1151, 1151, 2470285974885133422, 2064513407778516574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_7_3_5_b25_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.r suffix3285 = some suffix3316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.l T5_5.r.r ([0, 1, 1, 1, 1, 1151, 590005372964278270, 1, 1, 2712017174278967294, 1, 1, 1, 1151, 1151, 1, 1, 2098683270507957414, 1, 1693359647851506902, 1414136934831901766, 1, 1, 2981387933228588414, 2395920845243718822, 1, 1, 1151, 2103187650510855758, 1451364529646473214, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3316
  | decide +kernel

theorem ok_root_7_3_5_b25_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.l suffix3316 = some suffix3317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.l ([1758919784375685118] ++ tail) = some tail from by
      intro tail
      rfl) suffix3317
  | decide +kernel

theorem ok_root_7_3_5_b25_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.r suffix3317 = some suffix3318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.l.r T4_3.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3318
  | decide +kernel

theorem ok_root_7_3_5_b25_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.l suffix3318 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.l ([3771641839013638142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_7_3_5_b25_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.r suffix3319 = some suffix3320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.l T5_5.r.r ([3181117237740900230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3320
  | decide +kernel

theorem ok_root_7_3_5_b25_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.l suffix3320 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_7_3_5_b25_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.r suffix3321 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.l T4_3.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_7_3_5_b25_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.l suffix3322 = some suffix3351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.l ([0, 4249929354112961394, 3898235673612217366, 3200687149798493406, 3056413631696047806, 4016222204803893898, 4258528071912226346, 3201474399729135046, 2868129059632353278, 9, 9, 3511695282761485390, 9, 9, 3638473388669913970, 3318401636814162906, 3924931061044386250, 4023579243986803402, 2974627559694670850, 4177607628839467298, 4339332594642877010, 3038311273183456002, 2875979376265849926, 4276555058972621186, 13, 4412349151639009298, 4114777814323968138, 13, 3466531468731140850] ++ tail) = some tail from by
      intro tail
      rfl) suffix3351
  | decide +kernel

theorem ok_root_7_3_5_b25_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.r suffix3351 = some suffix3384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.l T5_5.r.r ([0, 3564477127999556878, 3171943067337789110, 1, 1, 1151, 1179, 2281276699119140862, 1668919512115671038, 9, 9, 9, 1, 9, 9, 9, 9, 4049831209096707158, 3450184651740544222, 2776055759617940854, 1, 1151, 1183, 2811904524332732414, 1902120349629480958, 4041998828989536770, 3843374535923071658, 3353237790655847430, 3199719578887953806, 3862233556930599186, 3627633264878115250, 3371797546471185486, 2984066092411231614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3384
  | decide +kernel

theorem ok_root_7_3_5_b25_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.l suffix3384 = some suffix3385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.l ([2381111182701702798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3385
  | decide +kernel

theorem ok_root_7_3_5_b25_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.r suffix3385 = some suffix3386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.l.r T4_3.l.r T5_5.r.r ([1858272091559333886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3386
  | decide +kernel

theorem ok_root_7_3_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_3.l.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.l T4_3.l T5_5.r suffix3112 = some suffix3386 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.r T2_6.r T3_7.l T4_3.l T5_5.r suffix3113 = some suffix3386
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3248)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3181)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3117)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3115)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3114)
            · exact ok_root_7_3_5_b25_b0
            · exact ok_root_7_3_5_b25_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3116)
            · exact ok_root_7_3_5_b25_b2
            · exact ok_root_7_3_5_b25_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3179)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3150)
            · exact ok_root_7_3_5_b25_b4
            · exact ok_root_7_3_5_b25_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3180)
            · exact ok_root_7_3_5_b25_b6
            · exact ok_root_7_3_5_b25_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3185)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3183)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3182)
            · exact ok_root_7_3_5_b25_b8
            · exact ok_root_7_3_5_b25_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3184)
            · exact ok_root_7_3_5_b25_b10
            · exact ok_root_7_3_5_b25_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3213)
            · exact ok_root_7_3_5_b25_b12
            · exact ok_root_7_3_5_b25_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3247)
            · exact ok_root_7_3_5_b25_b14
            · exact ok_root_7_3_5_b25_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3318)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3252)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3250)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3249)
            · exact ok_root_7_3_5_b25_b16
            · exact ok_root_7_3_5_b25_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3251)
            · exact ok_root_7_3_5_b25_b18
            · exact ok_root_7_3_5_b25_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3316)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3285)
            · exact ok_root_7_3_5_b25_b20
            · exact ok_root_7_3_5_b25_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3317)
            · exact ok_root_7_3_5_b25_b22
            · exact ok_root_7_3_5_b25_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3322)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3320)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3319)
            · exact ok_root_7_3_5_b25_b24
            · exact ok_root_7_3_5_b25_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3321)
            · exact ok_root_7_3_5_b25_b26
            · exact ok_root_7_3_5_b25_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3384)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3351)
            · exact ok_root_7_3_5_b25_b28
            · exact ok_root_7_3_5_b25_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3385)
            · exact ok_root_7_3_5_b25_b30
            · exact ok_root_7_3_5_b25_b31

theorem ok_root_7_3_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_3.r T5_5.l suffix3386 = some suffix3387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_3.r T5_5.l ([2011886383074954422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3387
  | decide +kernel

theorem ok_root_7_3_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.l T4_3.r T5_5.r suffix3387 = some suffix3388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_3.r.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.l T4_3.r T5_5.r ([971590181711359998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3388
  | decide +kernel

theorem ok_root_7_3_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.r T4_3.l T5_5.l suffix3388 = some suffix3548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_3.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.r T4_3.l T5_5.l ([0, 3029692936750111394, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2597703802740022294, 1135, 5, 1498746260591484574, 5, 1976181413233302410, 5, 5, 5, 3057616519014915010, 5, 2202011214152736230, 5, 2688392130849675906, 5, 5, 1850176015469387382, 5, 0, 17, 5, 5, 1697239968994302626, 5, 5, 17, 1337330497042258370, 17, 17, 5, 5, 3494456422777756798, 2508501373088366318, 2859783737263094018, 0, 13, 3426496053213100842, 13, 5, 3102976335879076290, 1914025493716614446, 4071056156713388314, 3629897731927832522, 13, 13, 3128708722396727202, 13, 3710214033234781786, 0, 1135, 1135, 1859181810798935838, 1354405479996538878, 1139, 1135, 1328531600580812502, 756144190957559726, 4143307453344070194, 1135, 2742362325772139686, 2382373422518353718, 3445250572155566202, 1135, 2418429312367238042, 1995091355290262734, 1167, 1135, 13, 1776828390219738382, 1139, 1135, 1831654437947198322, 1106460549096033662, 3664505135786436626, 1135, 2534048853194337082, 3818441161536743026, 1135, 2579731362321656282, 2246561746885856026, 13, 1687921879540051198, 0, 5, 2571552434430679010, 5, 2193250546684343930, 17, 3193049208073377458, 3129408011766752642, 2985512726091842906, 1868347339913742746, 2490486975897641846, 1391608151901079610, 3692947508639425610, 3193048740241711966, 0, 1139, 1139, 1098875279507709014, 405224712520605126, 1769912662697326362, 1152920115059521530, 900717402550491786, 234185130221337522, 2976876829501822778, 1155, 2112185212007529010, 1715868839843470106, 17, 2301337675628320442, 17, 1139, 1139, 1202008109381831410, 8642367105264958, 1147, 1147, 738586618358130978, 8749014901500466, 3512803935643296898, 1155, 2292327878984558850, 1155, 2967869175325565822, 1147, 1968069530346932122, 1155, 1598615147379206498, 648514264941284034, 3521265158898468962, 4125292990930487122, 2354718506259245962, 3129997890409948418, 0, 17, 3274114696249071330, 3900113752038499394, 3783020552258479234, 2967868114401494970, 2733681277182609490, 17, 3310143175701357494, 17, 4062243788848915570, 1805939325118884266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3548
  | decide +kernel

theorem ok_root_7_3_5_b29_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.l suffix3549 = some suffix3582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.l ([0, 5, 1561283423526460670, 5, 1, 5, 5, 5, 5, 5, 2111210683172396134, 5, 5, 5, 5, 5, 5, 1822535735727627638, 1317798729821986390, 1088677197138370382, 611005735068803070, 1588639092487232558, 1133494394616290534, 953767446794214894, 503192306329853598, 2661027511009287302, 2183329712166673766, 1805466169415573150, 1336828329180798838, 2327875814453943082, 1913289901449681890, 1616350590487502110, 1201808645038284230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3582
  | decide +kernel

theorem ok_root_7_3_5_b29_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.r suffix3582 = some suffix3607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.l T5_5.r.r ([0, 1164755777903140246, 1, 1061392957560593614, 1732710630172925182, 1291120612940455326, 1210420286386609726, 1, 1597730253579492382, 700392581397225294, 69405209620774910, 1, 1, 583738933167267254, 6891453770989150, 7523964997902158, 21, 1606486763826585182, 889948694365871998, 836559695622815742, 412786190643986430, 1408588011234401446, 809270972317179262, 719695104486416006, 133959185883733862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3607
  | decide +kernel

theorem ok_root_7_3_5_b29_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.l suffix3607 = some suffix3608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.l ([1115869906156650494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3608
  | decide +kernel

theorem ok_root_7_3_5_b29_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.r suffix3608 = some suffix3609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_3.l.r T5_5.r.r ([466890288691896318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3609
  | decide +kernel

theorem ok_root_7_3_5_b29_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_3.l.l T5_5.r.l suffix3609 = some suffix3610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_3.l.l T5_5.r.l ([1363718815006857938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3610
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_06
