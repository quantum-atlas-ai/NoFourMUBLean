import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_05.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_5_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.r T4_5.r T5_7.r suffix5528 = some suffix5566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_8.r T4_5.r T5_7.r ([0, 1864727737980029362, 1158704932126321822, 13, 852732836797418426, 2846283105953761994, 2387224364023930878, 2738197161841343162, 2027402681727344342, 1351765980675059014, 2080671367138903850, 1297414922151954810, 1783434212840457826, 0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 671801602225121570, 17, 2485995041082460922, 17, 2711175006134888450, 2224786718195993314, 1540239720680729258] ++ tail) = some tail from by
      intro tail
      rfl) suffix5566
  | decide +kernel

theorem ok_root_8_5_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_7.l suffix5566 = some suffix5566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5566
  | decide +kernel

theorem ok_root_8_5_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_7.r suffix5566 = some suffix5566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5566
  | decide +kernel

theorem ok_root_8_5_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_7.l suffix5566 = some suffix5603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_7.l ([0, 1793659146423906310, 3062455394999468574, 0, 3729682534548632654, 2954368798430044398, 4580356779342296318, 3017419617970372838, 0, 603, 603, 603, 603, 603, 603, 603, 603, 2152728627113963854, 603, 3841586893758133494, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 2062656574529499310, 603, 603, 603, 603, 1585275751525561142, 2936785296390434822] ++ tail) = some tail from by
      intro tail
      rfl) suffix5603
  | decide +kernel

theorem ok_root_8_5_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_7.r suffix5603 = some suffix5603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.l T4_5.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5603
  | decide +kernel

theorem ok_root_8_5_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_7.l suffix5603 = some suffix5603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5603
  | decide +kernel

theorem ok_root_8_5_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_7.r suffix5603 = some suffix5603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5603
  | decide +kernel

theorem ok_root_8_5_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_7.l suffix5603 = some suffix5729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_7.l ([0, 2198793757106626566, 1658823759361388550, 564067055301390846, 1560025931000811526, 339137762751746382, 2918639605083865094, 2089678627115295222, 0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 0, 655, 603, 603, 603, 655, 655, 603, 655, 655, 655, 603, 655, 603, 603, 655, 603, 655, 603, 603, 655, 2775043326291066886, 1855527026269609990, 0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 0, 655, 603, 655, 655, 603, 655, 655, 655, 603, 655, 655, 655, 603, 655, 603, 603, 603, 603, 655, 655, 603, 655, 2190080775979954182, 1, 2775016392526561286, 1891520071914197086, 2631275038345256966, 1720840665706106886] ++ tail) = some tail from by
      intro tail
      rfl) suffix5729
  | decide +kernel

theorem ok_root_8_5_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_7.r suffix5729 = some suffix5730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_8.r T4_5.r T5_7.r ([1085393896834545018] ++ tail) = some tail from by
      intro tail
      rfl) suffix5730
  | decide +kernel

theorem ok_root_8_5_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_7.l suffix5730 = some suffix5731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_7.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5731
  | decide +kernel

theorem ok_root_8_5_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_7.r suffix5731 = some suffix5731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5731
  | decide +kernel

theorem ok_root_8_5_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_7.l suffix5731 = some suffix5808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_7.l ([0, 17, 4607276797568308922, 17, 3508311388984476638, 17, 0, 1335, 2927347183393432166, 1151, 4246901561885111986, 603, 655, 603, 603, 1335, 17, 1335, 4607189089927465022, 1335, 655, 655, 655, 3490375769470026110, 3697611480555077998, 2873303876296720830, 603, 2936354322736791942, 603, 603, 21, 4247252361117647654, 17, 3904900071276995230, 17, 1335, 3625404473169511046, 0, 655, 655, 655, 655, 17, 655, 655, 655, 17, 655, 655, 4463073238424602570, 3850584505464686098, 0, 21, 21, 4607522524070299162, 21, 17, 1335, 655, 21, 21, 21, 17, 21, 4175027787341030410, 21, 0, 17, 655, 655, 655, 17, 17, 3634411689235489286, 17, 4021720707466462442, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5808
  | decide +kernel

theorem ok_root_8_5_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_7.r suffix5808 = some suffix5810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.l T4_5.r T5_7.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5810
  | decide +kernel

theorem ok_root_8_5_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_7.l suffix5810 = some suffix5811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_7.l ([3517319159096132826] ++ tail) = some tail from by
      intro tail
      rfl) suffix5811
  | decide +kernel

theorem ok_root_8_5_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_7.r suffix5811 = some suffix5811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5811
  | decide +kernel

theorem ok_root_8_5_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l suffix5812 = some suffix5813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l ([3625405194312680078] ++ tail) = some tail from by
      intro tail
      rfl) suffix5813
  | decide +kernel

theorem ok_root_8_5_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r suffix5813 = some suffix5814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r ([2774225143459988594] ++ tail) = some tail from by
      intro tail
      rfl) suffix5814
  | decide +kernel

theorem ok_root_8_5_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l suffix5814 = some suffix5847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l ([0, 603, 603, 603, 603, 603, 603, 603, 603, 655, 655, 603, 655, 655, 655, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 3923002456486429302, 655, 603, 603, 603, 655, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix5847
  | decide +kernel

theorem ok_root_8_5_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r suffix5847 = some suffix5878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r ([0, 655, 655, 655, 655, 655, 655, 603, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 603, 655, 655, 655, 603, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix5878
  | decide +kernel

theorem ok_root_8_5_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l suffix5878 = some suffix5879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l ([3850585481051324542] ++ tail) = some tail from by
      intro tail
      rfl) suffix5879
  | decide +kernel

theorem ok_root_8_5_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r suffix5879 = some suffix5880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r ([2729189439495578406] ++ tail) = some tail from by
      intro tail
      rfl) suffix5880
  | decide +kernel

theorem ok_root_8_5_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l suffix5880 = some suffix5913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l ([0, 603, 603, 603, 603, 603, 655, 103, 103, 655, 655, 603, 603, 655, 655, 103, 103, 603, 603, 603, 603, 603, 603, 103, 103, 603, 655, 603, 103, 3986360757474804214, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix5913
  | decide +kernel

theorem ok_root_8_5_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r suffix5913 = some suffix5946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r ([0, 655, 655, 603, 655, 655, 655, 103, 655, 655, 655, 655, 655, 655, 655, 103, 655, 655, 655, 603, 655, 655, 655, 103, 655, 655, 655, 603, 655, 655, 655, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix5946
  | decide +kernel

theorem ok_root_8_5_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l suffix5946 = some suffix5947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l ([4075764633121768770] ++ tail) = some tail from by
      intro tail
      rfl) suffix5947
  | decide +kernel

theorem ok_root_8_5_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r suffix5947 = some suffix5948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r ([3251606235884774994] ++ tail) = some tail from by
      intro tail
      rfl) suffix5948
  | decide +kernel

theorem ok_root_8_5_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l suffix5948 = some suffix5979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l ([0, 4607795332054422698, 655, 655, 655, 655, 655, 655, 655, 21, 4598524310188823922, 21, 655, 4608226134185326098, 655, 4608705198754871162, 655, 4265390016598221742, 17, 4607891840003318874, 655, 4292508388565451662, 655, 4607997436052378690, 655, 21, 4571608033612834114, 21, 4265293328294290522, 4608305075709572570, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix5979
  | decide +kernel

theorem ok_root_8_5_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r suffix5979 = some suffix6004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r ([0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix6004
  | decide +kernel

theorem ok_root_8_5_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l suffix6004 = some suffix6005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l ([4418064782436455450] ++ tail) = some tail from by
      intro tail
      rfl) suffix6005
  | decide +kernel

theorem ok_root_8_5_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r suffix6005 = some suffix6006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r ([3350685634079942018] ++ tail) = some tail from by
      intro tail
      rfl) suffix6006
  | decide +kernel

theorem ok_root_8_5_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l suffix6006 = some suffix6039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l ([0, 655, 655, 655, 655, 4608208834241590402, 655, 103, 103, 4608344907185657354, 655, 4608801990129358698, 655, 4608476874317133322, 655, 4608898785798821722, 655, 4328642747290510190, 655, 4608129411782169650, 655, 4364785902108582734, 655, 103, 103, 4607997556328019098, 4301427687019349058, 4608415061206824402, 655, 4608138310945805466, 4337570841837417514, 4608538232245278154, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix6039
  | decide +kernel

theorem ok_root_8_5_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r suffix6039 = some suffix6072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.l T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r ([0, 655, 655, 655, 655, 655, 655, 103, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 103, 103, 655, 655, 655, 655, 655, 655, 103, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix6072
  | decide +kernel

theorem ok_root_8_5_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l suffix6072 = some suffix6073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.l ([3499304190166196558] ++ tail) = some tail from by
      intro tail
      rfl) suffix6073
  | decide +kernel

theorem ok_root_8_5_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r suffix6073 = some suffix6073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6073
  | decide +kernel

theorem ok_root_8_5_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l suffix6073 = some suffix6074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.l ([3706469463963902070] ++ tail) = some tail from by
      intro tail
      rfl) suffix6074
  | decide +kernel

theorem ok_root_8_5_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r suffix6074 = some suffix6075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.l T4_5.r.r T5_7.l.r ([2666138507758207830] ++ tail) = some tail from by
      intro tail
      rfl) suffix6075
  | decide +kernel

theorem ok_root_8_5_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l suffix6075 = some suffix6076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.l ([3544542625579261958] ++ tail) = some tail from by
      intro tail
      rfl) suffix6076
  | decide +kernel

theorem ok_root_8_5_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r suffix6076 = some suffix6076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6076
  | decide +kernel

theorem ok_root_8_5_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l suffix6076 = some suffix6077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.l ([3553822168693530630] ++ tail) = some tail from by
      intro tail
      rfl) suffix6077
  | decide +kernel

theorem ok_root_8_5_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r suffix6077 = some suffix6078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.l T3_8.r.r T4_5.r.r T5_7.l.r ([2558052370364416470] ++ tail) = some tail from by
      intro tail
      rfl) suffix6078
  | decide +kernel

theorem ok_root_8_5_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l suffix6078 = some suffix6078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6078
  | decide +kernel

theorem ok_root_8_5_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r suffix6078 = some suffix6078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6078
  | decide +kernel

theorem ok_root_8_5_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l suffix6078 = some suffix6079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.l ([4201864804506985454] ++ tail) = some tail from by
      intro tail
      rfl) suffix6079
  | decide +kernel

theorem ok_root_8_5_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r suffix6079 = some suffix6080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.l T4_5.r.r T5_7.l.r ([3206569921926505874] ++ tail) = some tail from by
      intro tail
      rfl) suffix6080
  | decide +kernel

theorem ok_root_8_5_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l suffix6080 = some suffix6080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6080
  | decide +kernel

theorem ok_root_8_5_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r suffix6080 = some suffix6080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6080
  | decide +kernel

theorem ok_root_8_5_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l suffix6080 = some suffix6081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.l ([4220213566304019254] ++ tail) = some tail from by
      intro tail
      rfl) suffix6081
  | decide +kernel

theorem ok_root_8_5_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r suffix6081 = some suffix6082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_8.r.r T4_5.r.r T5_7.l.r ([3251606081652049058] ++ tail) = some tail from by
      intro tail
      rfl) suffix6082
  | decide +kernel

theorem ok_root_8_5_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_8.r T4_5.r T5_7.l suffix5811 = some suffix6082 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_8.r T4_5.r T5_7.l suffix5812 = some suffix6082
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
            · exact ok_root_8_5_7_b30_b0
            · exact ok_root_8_5_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5847)
            · exact ok_root_8_5_7_b30_b2
            · exact ok_root_8_5_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5879)
            · exact ok_root_8_5_7_b30_b4
            · exact ok_root_8_5_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5913)
            · exact ok_root_8_5_7_b30_b6
            · exact ok_root_8_5_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
            · exact ok_root_8_5_7_b30_b8
            · exact ok_root_8_5_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_8_5_7_b30_b10
            · exact ok_root_8_5_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
            · exact ok_root_8_5_7_b30_b12
            · exact ok_root_8_5_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6039)
            · exact ok_root_8_5_7_b30_b14
            · exact ok_root_8_5_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6073)
            · exact ok_root_8_5_7_b30_b16
            · exact ok_root_8_5_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_8_5_7_b30_b18
            · exact ok_root_8_5_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
            · exact ok_root_8_5_7_b30_b20
            · exact ok_root_8_5_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_8_5_7_b30_b22
            · exact ok_root_8_5_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
            · exact ok_root_8_5_7_b30_b24
            · exact ok_root_8_5_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6079)
            · exact ok_root_8_5_7_b30_b26
            · exact ok_root_8_5_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
            · exact ok_root_8_5_7_b30_b28
            · exact ok_root_8_5_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6081)
            · exact ok_root_8_5_7_b30_b30
            · exact ok_root_8_5_7_b30_b31

theorem ok_root_8_5_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_5.r T5_7.r suffix6082 = some suffix6094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_5.r T5_7.r ([0, 1711376146155447954, 2080671247421088962, 1306052592201934250, 878254702304659178, 2558052176238831642, 17, 2404930051077228450, 17, 17, 1828469548105212946, 2531030518802433530] ++ tail) = some tail from by
      intro tail
      rfl) suffix6094
  | decide +kernel

theorem ok_root_8_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_5.v).add T5_7.v) T1_10 T2_5 T3_8 T4_5 T5_7 suffix4474 = some suffix6094 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_8 T4_5 T5_7 suffix4475 = some suffix6094
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
            · exact ok_root_8_5_7_b0
            · exact ok_root_8_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4637)
            · exact ok_root_8_5_7_b2
            · exact ok_root_8_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
            · exact ok_root_8_5_7_b4
            · exact ok_root_8_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
            · exact ok_root_8_5_7_b6
            · exact ok_root_8_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
            · exact ok_root_8_5_7_b8
            · exact ok_root_8_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
            · exact ok_root_8_5_7_b10
            · exact ok_root_8_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
            · exact ok_root_8_5_7_b12
            · exact ok_root_8_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5528)
            · exact ok_root_8_5_7_b14
            · exact ok_root_8_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5566)
            · exact ok_root_8_5_7_b16
            · exact ok_root_8_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
            · exact ok_root_8_5_7_b18
            · exact ok_root_8_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
            · exact ok_root_8_5_7_b20
            · exact ok_root_8_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
            · exact ok_root_8_5_7_b22
            · exact ok_root_8_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5731)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5731)
            · exact ok_root_8_5_7_b24
            · exact ok_root_8_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5808)
            · exact ok_root_8_5_7_b26
            · exact ok_root_8_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
            · exact ok_root_8_5_7_b28
            · exact ok_root_8_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6082)
            · exact ok_root_8_5_7_b30
            · exact ok_root_8_5_7_b31

theorem ok_root_8_5_8 : run_root_8_5 T5_8 suffix6094 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_8 ([0, 1495203354704448718] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_5_9 : run_root_8_5 T5_9 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_5_10 : run_root_8_5 T5_10 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_5_11 : run_root_8_5 T5_11 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix3105 = some suffix6096 := by
  have h12 : allH [] run_root_8_5 suffix6096 = some suffix6096 := rfl
  have h11 := prepend (f := run_root_8_5) ok_root_8_5_11 h12
  have h10 := prepend (f := run_root_8_5) ok_root_8_5_10 h11
  have h9 := prepend (f := run_root_8_5) ok_root_8_5_9 h10
  have h8 := prepend (f := run_root_8_5) ok_root_8_5_8 h9
  have h7 := prepend (f := run_root_8_5) ok_root_8_5_7 h8
  have h6 := prepend (f := run_root_8_5) ok_root_8_5_6 h7
  have h5 := prepend (f := run_root_8_5) ok_root_8_5_5 h6
  have h4 := prepend (f := run_root_8_5) ok_root_8_5_4 h5
  have h3 := prepend (f := run_root_8_5) ok_root_8_5_3 h4
  have h2 := prepend (f := run_root_8_5) ok_root_8_5_2 h3
  have h1 := prepend (f := run_root_8_5) ok_root_8_5_1 h2
  have h0 := prepend (f := run_root_8_5) ok_root_8_5_0 h1
  exact h0

noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_6.v).add v.v) T1_10 T2_5 T3_8 T4_6 v

theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix6096 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix6096 = some suffix6097 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6097
  | decide +kernel

theorem ok_root_8_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_6.l suffix6098 = some suffix6107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_6.l ([0, 3611470650106464554, 3818873710296836418, 4467567261481515850, 4593667982464132322, 4611638521161491570, 3900113785768847218, 4611189345222920074, 4611136732191946586] ++ tail) = some tail from by
      intro tail
      rfl) suffix6107
  | decide +kernel

theorem ok_root_8_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_6.r suffix6107 = some suffix6310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_6.l T5_6.r ([0, 9, 9, 2931137436599413146, 2219208519517891058, 9, 9, 3435548832611887874, 9, 3575362739789392746, 0, 9, 9, 9, 9, 9, 9, 9, 655, 9, 9, 9, 9, 9, 603, 603, 9, 9, 9, 1151, 1151, 1151, 3183742691117407862, 655, 9, 1151, 9, 9, 3566382006124430858, 0, 603, 603, 9, 603, 603, 603, 9, 1151, 9, 9, 4079797010799551066, 0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 3075595156907477050, 2291547227755579618, 4611444765883942954, 0, 9, 1151, 1151, 1151, 9, 9, 1151, 1151, 1151, 1151, 9, 603, 603, 1151, 1151, 4611057317504342778, 1151, 1151, 1151, 1151, 1151, 3602612335893399978, 9, 0, 603, 603, 4017206946607774942, 9, 603, 603, 4080257332909915366, 603, 21, 4611479461232286998, 1151, 4611013363617618810, 603, 4530599239931182454, 3972170915957349878, 603, 603, 4611373822632385130, 603, 603, 603, 603, 603, 21, 603, 21, 1151, 603, 603, 4611004387262077602, 603, 0, 603, 603, 603, 1151, 603, 603, 603, 603, 603, 1151, 1151, 1151, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 3719916946537925114, 0, 1151, 1151, 1151, 9, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151, 1151, 1151, 1151, 1151, 603, 603, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix6310
  | decide +kernel

theorem ok_root_8_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_6.l suffix6310 = some suffix6311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_6.l ([3503322334212032386] ++ tail) = some tail from by
      intro tail
      rfl) suffix6311
  | decide +kernel

theorem ok_root_8_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_6.r suffix6311 = some suffix6312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_6.r T5_6.r ([3084004488124983330] ++ tail) = some tail from by
      intro tail
      rfl) suffix6312
  | decide +kernel

theorem ok_root_8_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_6.l T5_6.l suffix6312 = some suffix6317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_6.l T5_6.l ([0, 4008200833828845866, 4611612270719468534, 3918128227487770450, 4611119312097826586] ++ tail) = some tail from by
      intro tail
      rfl) suffix6317
  | decide +kernel

theorem ok_root_8_6_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.l suffix6318 = some suffix6319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.l ([2976384607824832922] ++ tail) = some tail from by
      intro tail
      rfl) suffix6319
  | decide +kernel

theorem ok_root_8_6_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.r suffix6319 = some suffix6320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.l T5_6.r.r ([2066226989934619138] ++ tail) = some tail from by
      intro tail
      rfl) suffix6320
  | decide +kernel

theorem ok_root_8_6_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.l suffix6320 = some suffix6321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.l ([2688030914572421762] ++ tail) = some tail from by
      intro tail
      rfl) suffix6321
  | decide +kernel

theorem ok_root_8_6_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.r suffix6321 = some suffix6322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_6.l.r T5_6.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6322
  | decide +kernel

theorem ok_root_8_6_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.l suffix6322 = some suffix6323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.l ([3066764540937021818] ++ tail) = some tail from by
      intro tail
      rfl) suffix6323
  | decide +kernel

theorem ok_root_8_6_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.r suffix6323 = some suffix6324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.l T5_6.r.r ([1877287066436258282] ++ tail) = some tail from by
      intro tail
      rfl) suffix6324
  | decide +kernel

theorem ok_root_8_6_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.l suffix6324 = some suffix6324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6324
  | decide +kernel

theorem ok_root_8_6_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.r suffix6324 = some suffix6325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.r T4_6.l.r T5_6.r.r ([1931259489493732082] ++ tail) = some tail from by
      intro tail
      rfl) suffix6325
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
