import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_02.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_4_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_11.l suffix5903 = some suffix6036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_11.l ([0, 1461457659629730186, 1209792642582394602, 5, 0, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 899, 631, 631, 631, 631, 631, 899, 899, 899, 631, 631, 899, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 2101558145217745526, 1524129821834599194, 1218386424878299394, 1164554335514851922, 0, 899, 899, 899, 631, 631, 899, 899, 899, 899, 899, 899, 899, 899, 4524001280611326502, 0, 899, 899, 899, 899, 631, 631, 899, 631, 899, 899, 899, 899, 899, 631, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 0, 899, 899, 899, 899, 631, 631, 631, 631, 899, 631, 631, 631, 899, 675, 899, 899, 675, 675, 675, 675, 899, 899, 899, 899, 899, 899, 899, 1569711176160950218, 4317122451651191574, 4574526288143848750] ++ tail) = some tail from by
      intro tail
      rfl) suffix6036
  | decide +kernel

theorem ok_root_1_4_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_11.r suffix6036 = some suffix6045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_11.r ([0, 5, 0, 631, 899, 675, 675, 675, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix6045
  | decide +kernel

theorem ok_root_1_4_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_11.l suffix6045 = some suffix6203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_11.l ([0, 953681200642380678, 0, 540053533982986598, 639009442901267078, 631, 631, 1, 1, 1, 899, 899, 324100697404477494, 441088588428349774, 899, 631, 1346020815645196294, 1274103967777681414, 611821045636166270, 899, 1, 1228910195720777734, 899, 1, 1427129597950889990, 1544470204606648326, 1813964210872623110, 1778287120277880838, 2075010763735531526, 899176209605678666, 818331318604568490, 593446006952547150, 476607503363257474, 0, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 467811410785718742, 899, 899, 899, 1255887632606310406, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 0, 899, 899, 899, 899, 631, 631, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 675, 899, 899, 899, 899, 899, 899, 899, 899, 899, 899, 0, 188992725822042126, 225030241590972590, 1, 540220196179529734, 1291942427179950086, 1247029550522527750, 1, 1, 1, 441202980704808966, 1, 1427067947998822406, 1, 188473884637647598, 899, 8760891424272518, 8822412560863454, 882194571470884870, 899, 1143314972291416070, 1116407663682342918, 359681039230300670, 899, 1, 252043111964971014, 1174796468222906374, 899, 1, 1345976817991884806, 0, 342035716236120462, 432037211098059350, 899, 899, 1409150031802490886, 1382225130998992902, 495210897304719566, 899, 899, 1, 899, 899, 107875061397983630, 17, 899, 899, 1089517947267682310, 1044613823761985542, 899, 899, 279091020690362510, 899, 899, 1310071131999268870, 1265158238161965062, 1336069353774838994, 3538958387621175302, 3909123790059180542, 1939902645931548678, 1922270843150385158] ++ tail) = some tail from by
      intro tail
      rfl) suffix6203
  | decide +kernel

theorem ok_root_1_4_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_11.r suffix6203 = some suffix6224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_11.r ([0, 1724569560352297838, 0, 899, 899, 899, 899, 675, 899, 899, 899, 899, 899, 0, 1080844836506480646, 899, 899, 801639492170781150, 17, 899, 2021640880749810694] ++ tail) = some tail from by
      intro tail
      rfl) suffix6224
  | decide +kernel

theorem ok_root_1_4_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_11.l suffix6224 = some suffix6463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_11.l ([0, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 21, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 0, 3493529441627799558, 3853042092845649926, 0, 631, 631, 631, 631, 631, 631, 899, 631, 631, 899, 631, 899, 631, 899, 899, 0, 631, 631, 631, 631, 631, 631, 631, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 899, 631, 631, 631, 631, 631, 899, 631, 899, 631, 899, 631, 899, 631, 899, 899, 899, 899, 899, 631, 899, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 4607522606692284450, 4608137684504303946, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 4122975096392176478, 631, 4544937378560604186, 631, 335, 631, 4464228483752523570, 631, 4338655296952866130, 631, 4517977456509974442, 631, 4491654770716570786, 631, 4365720875157107938, 631, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 3922890358092007522, 4077432920064040966, 4609472723261997638, 4608837511479538006, 4609241482996118382] ++ tail) = some tail from by
      intro tail
      rfl) suffix6463
  | decide +kernel

theorem ok_root_1_4_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_11.r suffix6463 = some suffix6500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_11.r ([0, 0, 631, 631, 0, 631, 3861091331851644406, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 675, 631, 631, 631, 631, 631, 4547514126127033398, 0, 631, 631, 631, 631, 631, 631, 631, 631, 3907162953412130818, 4547089718891628106, 4609627918182208826] ++ tail) = some tail from by
      intro tail
      rfl) suffix6500
  | decide +kernel

theorem ok_root_1_4_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l suffix6501 = some suffix6530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l ([0, 631, 631, 1, 631, 631, 631, 1, 631, 631, 631, 631, 631, 631, 631, 1, 631, 631, 631, 1, 631, 1, 631, 1, 1, 631, 631, 1, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix6530
  | decide +kernel

theorem ok_root_1_4_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r suffix6530 = some suffix6553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix6553
  | decide +kernel

theorem ok_root_1_4_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l suffix6553 = some suffix6554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l ([2516291728225443846] ++ tail) = some tail from by
      intro tail
      rfl) suffix6554
  | decide +kernel

theorem ok_root_1_4_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r suffix6554 = some suffix6555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r ([2642642811347877894] ++ tail) = some tail from by
      intro tail
      rfl) suffix6555
  | decide +kernel

theorem ok_root_1_4_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l suffix6555 = some suffix6556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l ([3461729860637925382] ++ tail) = some tail from by
      intro tail
      rfl) suffix6556
  | decide +kernel

theorem ok_root_1_4_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r suffix6556 = some suffix6557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r ([3826837213563564038] ++ tail) = some tail from by
      intro tail
      rfl) suffix6557
  | decide +kernel

theorem ok_root_1_4_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l suffix6557 = some suffix6558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6558
  | decide +kernel

theorem ok_root_1_4_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r suffix6558 = some suffix6559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r ([3309002988440117254] ++ tail) = some tail from by
      intro tail
      rfl) suffix6559
  | decide +kernel

theorem ok_root_1_4_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l suffix6559 = some suffix6560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l ([2759284132669358086] ++ tail) = some tail from by
      intro tail
      rfl) suffix6560
  | decide +kernel

theorem ok_root_1_4_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r suffix6560 = some suffix6561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r ([2912727242354155526] ++ tail) = some tail from by
      intro tail
      rfl) suffix6561
  | decide +kernel

theorem ok_root_1_4_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l suffix6561 = some suffix6562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6562
  | decide +kernel

theorem ok_root_1_4_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r suffix6562 = some suffix6563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6563
  | decide +kernel

theorem ok_root_1_4_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l suffix6563 = some suffix6564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6564
  | decide +kernel

theorem ok_root_1_4_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r suffix6564 = some suffix6565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r ([3556516455781466118] ++ tail) = some tail from by
      intro tail
      rfl) suffix6565
  | decide +kernel

theorem ok_root_1_4_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l suffix6565 = some suffix6565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6565
  | decide +kernel

theorem ok_root_1_4_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r suffix6565 = some suffix6566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6566
  | decide +kernel

theorem ok_root_1_4_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l suffix6566 = some suffix6599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l ([0, 899, 631, 2156289639996801030, 899, 335, 335, 335, 335, 899, 631, 1, 899, 4240045249119727622, 631, 1, 899, 899, 899, 335, 899, 335, 335, 335, 335, 899, 899, 899, 899, 899, 899, 899, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix6599
  | decide +kernel

theorem ok_root_1_4_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r suffix6599 = some suffix6632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 899, 631, 631, 631, 631, 631, 631, 631, 899, 899, 631, 631, 335, 631, 899, 631, 899, 899, 631, 631, 899, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix6632
  | decide +kernel

theorem ok_root_1_4_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l suffix6632 = some suffix6659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l ([0, 1, 2138398197928476678, 1, 1, 335, 335, 1, 1, 1, 1, 1, 2084214505345982470, 899, 723, 2066314284372869126, 335, 335, 335, 335, 1, 899, 1, 1, 1, 899, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6659
  | decide +kernel

theorem ok_root_1_4_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r suffix6659 = some suffix6692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r ([0, 899, 899, 2129443672228126726, 2147528327854555142, 2885809999939371014, 2939932162744950790, 1, 2759797214365999110, 899, 899, 1, 2174506048157384710, 2840747782831554566, 2894861188207198214, 1, 1, 899, 899, 2093423714260213766, 2111534740994228230, 335, 899, 2849763688089837574, 2903868275906011142, 899, 899, 2156412622199332870, 899, 899, 899, 2813699865558007814, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix6692
  | decide +kernel

theorem ok_root_1_4_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l suffix6692 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 3997498924439564294, 631, 1, 631, 1, 631, 1, 335, 335, 335, 335, 335, 335, 335, 335, 4366248641149415862, 631, 3997507772105650182, 899, 4168028684868637526, 4086981483720020958, 1, 3952225338938405510] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_1_4_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r suffix6724 = some suffix6757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r ([0, 631, 631, 335, 631, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 335, 631, 335, 631, 335, 335, 631, 631, 631, 631, 631, 631, 631, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix6757
  | decide +kernel

theorem ok_root_1_4_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l suffix6757 = some suffix6758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l ([3362668351224496134] ++ tail) = some tail from by
      intro tail
      rfl) suffix6758
  | decide +kernel

theorem ok_root_1_4_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r suffix6758 = some suffix6759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r ([3673679856625963014] ++ tail) = some tail from by
      intro tail
      rfl) suffix6759
  | decide +kernel

theorem ok_root_1_4_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l suffix6759 = some suffix6783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l ([0, 2336200957791887366, 899, 1, 899, 1, 899, 1, 1, 899, 899, 899, 899, 899, 899, 1, 899, 2552013623608090630, 899, 1, 899, 899, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6783
  | decide +kernel

theorem ok_root_1_4_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r suffix6783 = some suffix6804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r ([0, 899, 631, 899, 899, 631, 631, 899, 631, 899, 899, 899, 899, 899, 631, 899, 899, 899, 899, 899, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix6804
  | decide +kernel

theorem ok_root_1_4_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l suffix6804 = some suffix6805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l ([2669229697881292806] ++ tail) = some tail from by
      intro tail
      rfl) suffix6805
  | decide +kernel

theorem ok_root_1_4_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r suffix6805 = some suffix6806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r ([2813608433706786822] ++ tail) = some tail from by
      intro tail
      rfl) suffix6806
  | decide +kernel

theorem ok_root_1_4_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l suffix6806 = some suffix6807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l ([3745105157993721862] ++ tail) = some tail from by
      intro tail
      rfl) suffix6807
  | decide +kernel

theorem ok_root_1_4_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r suffix6807 = some suffix6820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r ([0, 631, 631, 631, 631, 631, 631, 899, 631, 631, 3916240522342642318, 631, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix6820
  | decide +kernel

theorem ok_root_1_4_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l suffix6820 = some suffix6821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6821
  | decide +kernel

theorem ok_root_1_4_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r suffix6821 = some suffix6822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r ([3461923408851189766] ++ tail) = some tail from by
      intro tail
      rfl) suffix6822
  | decide +kernel

theorem ok_root_1_4_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_11.l suffix6500 = some suffix6822 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.r T3_1.r T4_4.r T5_11.l suffix6501 = some suffix6822
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6530)
            · exact ok_root_1_4_11_b30_b0
            · exact ok_root_1_4_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6554)
            · exact ok_root_1_4_11_b30_b2
            · exact ok_root_1_4_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6556)
            · exact ok_root_1_4_11_b30_b4
            · exact ok_root_1_4_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
            · exact ok_root_1_4_11_b30_b6
            · exact ok_root_1_4_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
            · exact ok_root_1_4_11_b30_b8
            · exact ok_root_1_4_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
            · exact ok_root_1_4_11_b30_b10
            · exact ok_root_1_4_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6564)
            · exact ok_root_1_4_11_b30_b12
            · exact ok_root_1_4_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
            · exact ok_root_1_4_11_b30_b14
            · exact ok_root_1_4_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
            · exact ok_root_1_4_11_b30_b16
            · exact ok_root_1_4_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6659)
            · exact ok_root_1_4_11_b30_b18
            · exact ok_root_1_4_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6724)
            · exact ok_root_1_4_11_b30_b20
            · exact ok_root_1_4_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
            · exact ok_root_1_4_11_b30_b22
            · exact ok_root_1_4_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
            · exact ok_root_1_4_11_b30_b24
            · exact ok_root_1_4_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6805)
            · exact ok_root_1_4_11_b30_b26
            · exact ok_root_1_4_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
            · exact ok_root_1_4_11_b30_b28
            · exact ok_root_1_4_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6821)
            · exact ok_root_1_4_11_b30_b30
            · exact ok_root_1_4_11_b30_b31

theorem ok_root_1_4_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_11.r suffix6822 = some suffix6938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_11.r ([0, 4098272660772074550, 2823155656882716678, 3673679461270753982, 3574965307740049486, 0, 631, 631, 631, 2274165180920848390, 631, 631, 631, 631, 631, 899, 631, 631, 631, 631, 675, 675, 899, 631, 631, 631, 675, 899, 899, 899, 899, 631, 631, 631, 899, 0, 3364184735849416394, 3238085242850568146, 675, 3859581506113169242, 0, 2174734463208742918, 2210886216601772038, 2165621762402541574, 3012068706884354054, 3093221203426058246, 2813901810772115462, 2201694660028194822, 2948983359602712582, 2759832415892774918, 899, 899, 2138661737306210310, 2165788707856777222, 899, 899, 2957990430130053126, 3030135753195192326, 899, 899, 899, 899, 899, 899, 2958034444912934918, 3301107747535470990, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 0, 675, 3646112505554801842, 3762836659640931842, 3672966977467815210, 3691201278344754242, 3691755432490201574, 3511497098026533930, 0, 899, 899, 631, 899, 3021164961601847302, 0, 631, 631, 631, 631, 3772965730592665606, 3782007744684511734] ++ tail) = some tail from by
      intro tail
      rfl) suffix6938
  | decide +kernel

theorem ok_root_1_4_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_11.v) T1_8 T2_2 T3_1 T4_4 T5_11 suffix2175 = some suffix6938 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_2 T3_1 T4_4 T5_11 suffix2176 = some suffix6938
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_1_4_11_b0
            · exact ok_root_1_4_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
            · exact ok_root_1_4_11_b2
            · exact ok_root_1_4_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
            · exact ok_root_1_4_11_b4
            · exact ok_root_1_4_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2573)
            · exact ok_root_1_4_11_b6
            · exact ok_root_1_4_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_1_4_11_b8
            · exact ok_root_1_4_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_1_4_11_b10
            · exact ok_root_1_4_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_1_4_11_b12
            · exact ok_root_1_4_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_1_4_11_b14
            · exact ok_root_1_4_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5903)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
            · exact ok_root_1_4_11_b16
            · exact ok_root_1_4_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_1_4_11_b18
            · exact ok_root_1_4_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
            · exact ok_root_1_4_11_b20
            · exact ok_root_1_4_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5594)
            · exact ok_root_1_4_11_b22
            · exact ok_root_1_4_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
            · exact ok_root_1_4_11_b24
            · exact ok_root_1_4_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
            · exact ok_root_1_4_11_b26
            · exact ok_root_1_4_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6463)
            · exact ok_root_1_4_11_b28
            · exact ok_root_1_4_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
            · exact ok_root_1_4_11_b30
            · exact ok_root_1_4_11_b31

theorem ok_root_1_4 : run_root_1 T4_4 suffix324 = some suffix6938 := by
  have h12 : allH [] run_root_1_4 suffix6938 = some suffix6938 := rfl
  have h11 := prepend (f := run_root_1_4) ok_root_1_4_11 h12
  have h10 := prepend (f := run_root_1_4) ok_root_1_4_10 h11
  have h9 := prepend (f := run_root_1_4) ok_root_1_4_9 h10
  have h8 := prepend (f := run_root_1_4) ok_root_1_4_8 h9
  have h7 := prepend (f := run_root_1_4) ok_root_1_4_7 h8
  have h6 := prepend (f := run_root_1_4) ok_root_1_4_6 h7
  have h5 := prepend (f := run_root_1_4) ok_root_1_4_5 h6
  have h4 := prepend (f := run_root_1_4) ok_root_1_4_4 h5
  have h3 := prepend (f := run_root_1_4) ok_root_1_4_3 h4
  have h2 := prepend (f := run_root_1_4) ok_root_1_4_2 h3
  have h1 := prepend (f := run_root_1_4) ok_root_1_4_1 h2
  have h0 := prepend (f := run_root_1_4) ok_root_1_4_0 h1
  exact h0

theorem ok_root_1_5 : run_root_1 T4_5 suffix6938 = some suffix6989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 0, 268821452853870598, 0, 2002793745038270470, 1759362785145233414, 1, 0, 0, 44428095189422486, 161767447824536286, 8118544261313390, 800936066588811270, 648297211239469062, 0, 783624543973118382, 0, 1769032410967662598, 1958657643977523206, 3137813005667876870, 3200810297219514958, 2129109609462472710, 2273540881462190086, 3047636155499290630, 3336107642558832646, 0, 2247001553101865486, 3137627960780833898, 2472155815946133510, 3327034231878492726, 3227805506285143098, 0, 1507728361187123206, 1472024856526815238, 1, 1931145693181165574, 0, 0, 2354153457249804294, 2471479757521412102, 1, 3191874402785198086, 1, 1, 1, 0, 2624918280273526790, 3453333156859445254, 3426223374642111014, 2696756418394030086, 3282047541644648454] ++ tail) = some tail from by
      intro tail
      rfl) suffix6989
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix6989 = some suffix6991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([8328382952267942, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6991
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix6991 = some suffix6992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([585366803370489770] ++ tail) = some tail from by
      intro tail
      rfl) suffix6992
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix6992 = some suffix6994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6994
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix6994 = some suffix6997 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6997
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix6997 = some suffix6998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6998
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix6998 = some suffix6998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6998
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix46 = some suffix6998 := by
  have h12 : allH [] run_root_1 suffix6998 = some suffix6998 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_2.v).add T3_2.v).add v.v) T1_8 T2_2 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix6998 = some suffix6999 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([2174045800391253910] ++ tail) = some tail from by
      intro tail
      rfl) suffix6999
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix6999 = some suffix7000 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7000
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix7000 = some suffix7000 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7000
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix7000 = some suffix7009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 3017419831925744666, 0, 3688454531590850346, 17, 0, 4553680190041606554, 4418036188547537562, 3906300936756996754] ++ tail) = some tail from by
      intro tail
      rfl) suffix7009
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix7009 = some suffix7120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 3317208995125152090, 13, 3443723200879322874, 0, 0, 4491079290031656966, 3398231221928239110, 3636210308792041478, 4400022331976078426, 3924500870438793222, 4463645610510577670, 3379997539098820614, 0, 0, 3870465654296770066, 3618571938318882610, 3654882210599941210, 3483824589471053274, 3799102951741919990, 3573984542881707242, 0, 3709303638354563854, 3362482486279669394, 4609680653522391222, 3700552315979071494, 0, 4122139467571566418, 3807362482644989946, 3825623172069578098, 3618659899265955466, 4356353036289594930, 21, 3987849515577685034, 3735832654314272162, 4463704953386252522, 4068078679521474826, 4041294576621221586, 3789436045074159482, 4607890647385348106, 4275253058205317242, 4248521731947083194, 3942620004896691898, 0, 3618501569339816026, 3483683851781322554, 3573826212972369562, 3816316905073162522, 3618536753728739306, 13, 21, 3744690319694010202, 3600724665191012306, 0, 3672958181794132990, 3510881371640943970, 3817214107316572782, 3619073315763901514, 3556304396183868134, 3807670346219623754, 3627693486816556618, 3672966977920676846, 3519888570937603394, 3987928680431645678, 3762889436467377490, 3853269292664910382, 3655119705019225094, 3699768672939988450, 0, 13, 3483982919044814218, 3492699847154276090, 13, 13, 13, 3600865402947827266, 3492840584500049650, 3520029308291757370, 13, 3573755844270175874, 3825086610445424546, 3501407979262961738, 3627570341656778362, 3380109856536995754, 0, 4222133453132182118, 21, 4527788906287985722, 4140831164866401730, 0, 3888858284143613618, 0, 4024546815934885966, 3754313245938578158, 1, 4231255001604567574, 3934131775314850834, 4024590882332815366, 3826414820491940438, 4357487955829223430, 4168450897224651326, 4024775557160480774, 0, 3583167663904642186, 3736061352581870938, 3591998941022082626, 3646253243101869062, 3520134861273838898, 3907312487505597466, 3817557154659218006, 3465862967251293850] ++ tail) = some tail from by
      intro tail
      rfl) suffix7120
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix7120 = some suffix7127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 0, 0, 3466329160743604854, 3218499239532209698, 3353845852567216134, 3655836586424381982] ++ tail) = some tail from by
      intro tail
      rfl) suffix7127
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix7127 = some suffix7127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7127
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix7127 = some suffix7127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7127
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix7127 = some suffix7128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([1598351264682947034] ++ tail) = some tail from by
      intro tail
      rfl) suffix7128
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix7128 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 3810041906363244574, 3029772342015762438, 2571464223732674566, 0, 3791375584179553410, 3484369947731945322, 0, 3629239086228733958, 4106681489697857542, 3574747067196801030, 3346065776127393798, 3746972906218438790, 2742160162477764614, 3021261760845537286, 3300466517139537926, 0, 4610907708908372270, 4087949896888360966, 3417154602794271914, 3475635427579970054, 3263253761797563738, 2939755449595348970, 13, 0, 2625594740241052286, 2688064043783042250, 2517508718652280862, 2607192764679934486, 13, 1787925029229302582, 1958304982372971946, 0, 13, 2615263180513846650, 13, 0, 3546655082862896938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_2.v).add T4_10.v).add v.v) T1_8 T2_2 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix7166 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix7166 = some suffix7171 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_8 ([0, 3593017676569427974, 3030401131607115698, 2958467181088285566, 2921572510071777162] ++ tail) = some tail from by
      intro tail
      rfl) suffix7171
  | decide +kernel

theorem ok_root_2_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.l T4_10.l T5_9.l suffix7172 = some suffix7173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.l T4_10.l T5_9.l ([4611366199601919394] ++ tail) = some tail from by
      intro tail
      rfl) suffix7173
  | decide +kernel

theorem ok_root_2_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.l T4_10.l T5_9.r suffix7173 = some suffix7174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.l T4_10.l T5_9.r ([4610723085207836666] ++ tail) = some tail from by
      intro tail
      rfl) suffix7174
  | decide +kernel

theorem ok_root_2_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.l T4_10.r T5_9.l suffix7174 = some suffix7174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7174
  | decide +kernel

theorem ok_root_2_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.l T4_10.r T5_9.r suffix7174 = some suffix7174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7174
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
