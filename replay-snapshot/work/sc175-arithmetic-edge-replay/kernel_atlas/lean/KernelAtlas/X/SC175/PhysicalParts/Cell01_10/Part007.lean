import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_10.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_9_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_9.l T5_7.r suffix8728 = some suffix8737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_9.l T5_7.r ([0, 4427044433409760146, 3544338820504624182, 3969317750194576446, 3770565278639857254, 3706468741460249434, 17, 4580606417970405254, 3832569944022628402] ++ tail) = some tail from by
      intro tail
      rfl) suffix8737
  | decide +kernel

theorem ok_root_1_9_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.l T4_9.r T5_7.l suffix8737 = some suffix8738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.l T4_9.r T5_7.l ([3564566645387041674] ++ tail) = some tail from by
      intro tail
      rfl) suffix8738
  | decide +kernel

theorem ok_root_1_9_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_9.r T5_7.r suffix8738 = some suffix8739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_9.r T5_7.r ([3045702831039323678] ++ tail) = some tail from by
      intro tail
      rfl) suffix8739
  | decide +kernel

theorem ok_root_1_9_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_9.l T5_7.l suffix8739 = some suffix8892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_9.l T5_7.l ([0, 0, 187, 187, 187, 187, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 3951877024389274082, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 0, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 0, 187, 187, 187, 187, 187, 187, 3350686306590984122, 0, 187, 187, 187, 187, 187, 187, 187, 187, 1071, 1071, 1071, 1071, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 3986920924297116830, 3026471301365993470, 1140149574631298754, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 1105013579766094298, 0, 187, 187, 187, 187, 187, 187, 187, 187, 2999405073363920242, 3589376976626513698, 1369102961257575466, 13, 2801246470343386834, 3116498607140366466, 1630311309888263650, 1342081379859470194] ++ tail) = some tail from by
      intro tail
      rfl) suffix8892
  | decide +kernel

theorem ok_root_1_9_7_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l suffix8893 = some suffix8926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix8926
  | decide +kernel

theorem ok_root_1_9_7_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r suffix8926 = some suffix8954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r ([0, 1419, 3062454029962070186, 1419, 1419, 187, 1419, 187, 1419, 1419, 1419, 1419, 187, 1419, 187, 1419, 187, 3724553595653277562, 187, 1864497739843945946, 187, 1594281830828861202, 17, 17, 187, 17, 187, 1783432860442150770] ++ tail) = some tail from by
      intro tail
      rfl) suffix8954
  | decide +kernel

theorem ok_root_1_9_7_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l suffix8954 = some suffix8978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l ([0, 187, 187, 187, 187, 187, 1415690972712820734, 187, 1419, 187, 187, 187, 1775706018962759678, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix8978
  | decide +kernel

theorem ok_root_1_9_7_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r suffix8978 = some suffix8979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r ([887480553855307774] ++ tail) = some tail from by
      intro tail
      rfl) suffix8979
  | decide +kernel

theorem ok_root_1_9_7_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l suffix8979 = some suffix9012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix9012
  | decide +kernel

theorem ok_root_1_9_7_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r suffix9012 = some suffix9045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r ([0, 187, 5365150978316066, 187, 1419, 187, 5906041610524458, 187, 6319277266647066, 187, 1419, 187, 1419, 187, 5756550995646274, 187, 6222545979684938, 187, 427850433189025050, 187, 4925535674906226, 187, 5259812761556378, 187, 5756576899659458, 187, 17, 187, 4547389666711202, 187, 5013599541925274, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix9045
  | decide +kernel

theorem ok_root_1_9_7_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l suffix9045 = some suffix9074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix9074
  | decide +kernel

theorem ok_root_1_9_7_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r suffix9074 = some suffix9075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r ([627002821171093502] ++ tail) = some tail from by
      intro tail
      rfl) suffix9075
  | decide +kernel

theorem ok_root_1_9_7_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l suffix9075 = some suffix9100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l ([0, 187, 187, 187, 1419, 187, 187, 187, 187, 1071, 1071, 17, 187, 1071, 187, 1071, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix9100
  | decide +kernel

theorem ok_root_1_9_7_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r suffix9100 = some suffix9101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r ([2485993838340882154] ++ tail) = some tail from by
      intro tail
      rfl) suffix9101
  | decide +kernel

theorem ok_root_1_9_7_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l suffix9101 = some suffix9102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l ([1954569919192395654] ++ tail) = some tail from by
      intro tail
      rfl) suffix9102
  | decide +kernel

theorem ok_root_1_9_7_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r suffix9102 = some suffix9103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r ([1432151959311601446] ++ tail) = some tail from by
      intro tail
      rfl) suffix9103
  | decide +kernel

theorem ok_root_1_9_7_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l suffix9103 = some suffix9136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix9136
  | decide +kernel

theorem ok_root_1_9_7_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r suffix9136 = some suffix9137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r ([139619892880603754] ++ tail) = some tail from by
      intro tail
      rfl) suffix9137
  | decide +kernel

theorem ok_root_1_9_7_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l suffix9137 = some suffix9168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l ([0, 187, 187, 187, 7286493948419018, 187, 187, 187, 187, 187, 1071, 1071, 7312864804387966, 187, 187, 1071, 1071, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 6125891318504122, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix9168
  | decide +kernel

theorem ok_root_1_9_7_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r suffix9168 = some suffix9169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r ([5347386154417174] ++ tail) = some tail from by
      intro tail
      rfl) suffix9169
  | decide +kernel

theorem ok_root_1_9_7_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l suffix9169 = some suffix9170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l ([2531030484450830098] ++ tail) = some tail from by
      intro tail
      rfl) suffix9170
  | decide +kernel

theorem ok_root_1_9_7_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r suffix9170 = some suffix9171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r ([2197763931611801666] ++ tail) = some tail from by
      intro tail
      rfl) suffix9171
  | decide +kernel

theorem ok_root_1_9_7_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l suffix9171 = some suffix9172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l ([2720181866326157530] ++ tail) = some tail from by
      intro tail
      rfl) suffix9172
  | decide +kernel

theorem ok_root_1_9_7_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r suffix9172 = some suffix9173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r ([2152728038433556994] ++ tail) = some tail from by
      intro tail
      rfl) suffix9173
  | decide +kernel

theorem ok_root_1_9_7_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l suffix9173 = some suffix9174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l ([1076368702027462154] ++ tail) = some tail from by
      intro tail
      rfl) suffix9174
  | decide +kernel

theorem ok_root_1_9_7_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r suffix9174 = some suffix9175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r ([860195696592181114] ++ tail) = some tail from by
      intro tail
      rfl) suffix9175
  | decide +kernel

theorem ok_root_1_9_7_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l suffix9175 = some suffix9180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l ([0, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix9180
  | decide +kernel

theorem ok_root_1_9_7_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r suffix9180 = some suffix9181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r ([139620194089859354] ++ tail) = some tail from by
      intro tail
      rfl) suffix9181
  | decide +kernel

theorem ok_root_1_9_7_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l suffix9181 = some suffix9182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9182
  | decide +kernel

theorem ok_root_1_9_7_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r suffix9182 = some suffix9183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9183
  | decide +kernel

theorem ok_root_1_9_7_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l suffix9183 = some suffix9184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l ([2612095199909677426] ++ tail) = some tail from by
      intro tail
      rfl) suffix9184
  | decide +kernel

theorem ok_root_1_9_7_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r suffix9184 = some suffix9185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r ([2260814240105482794] ++ tail) = some tail from by
      intro tail
      rfl) suffix9185
  | decide +kernel

theorem ok_root_1_9_7_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l suffix9185 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l ([1423145520929511210] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_1_9_7_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r suffix9186 = some suffix9187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r ([1279030152515344426] ++ tail) = some tail from by
      intro tail
      rfl) suffix9187
  | decide +kernel

theorem ok_root_1_9_7_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l suffix9187 = some suffix9188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l ([1040339887216220330] ++ tail) = some tail from by
      intro tail
      rfl) suffix9188
  | decide +kernel

theorem ok_root_1_9_7_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r suffix9188 = some suffix9189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r ([851188445336410522] ++ tail) = some tail from by
      intro tail
      rfl) suffix9189
  | decide +kernel

theorem ok_root_1_9_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_9.l T5_7.r suffix8892 = some suffix9189 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_10.r T3_1.r T4_9.l T5_7.r suffix8893 = some suffix9189
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
            · exact ok_root_1_9_7_b29_b0
            · exact ok_root_1_9_7_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8978)
            · exact ok_root_1_9_7_b29_b2
            · exact ok_root_1_9_7_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
            · exact ok_root_1_9_7_b29_b4
            · exact ok_root_1_9_7_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9074)
            · exact ok_root_1_9_7_b29_b6
            · exact ok_root_1_9_7_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9100)
            · exact ok_root_1_9_7_b29_b8
            · exact ok_root_1_9_7_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
            · exact ok_root_1_9_7_b29_b10
            · exact ok_root_1_9_7_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
            · exact ok_root_1_9_7_b29_b12
            · exact ok_root_1_9_7_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9168)
            · exact ok_root_1_9_7_b29_b14
            · exact ok_root_1_9_7_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9170)
            · exact ok_root_1_9_7_b29_b16
            · exact ok_root_1_9_7_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9172)
            · exact ok_root_1_9_7_b29_b18
            · exact ok_root_1_9_7_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9174)
            · exact ok_root_1_9_7_b29_b20
            · exact ok_root_1_9_7_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9180)
            · exact ok_root_1_9_7_b29_b22
            · exact ok_root_1_9_7_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9182)
            · exact ok_root_1_9_7_b29_b24
            · exact ok_root_1_9_7_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
            · exact ok_root_1_9_7_b29_b26
            · exact ok_root_1_9_7_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
            · exact ok_root_1_9_7_b29_b28
            · exact ok_root_1_9_7_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9188)
            · exact ok_root_1_9_7_b29_b30
            · exact ok_root_1_9_7_b29_b31

theorem ok_root_1_9_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_9.r T5_7.l suffix9189 = some suffix9194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_9.r T5_7.l ([0, 3137446079746809222, 313470580402105390, 3109764825791389542, 943507845677780086] ++ tail) = some tail from by
      intro tail
      rfl) suffix9194
  | decide +kernel

theorem ok_root_1_9_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_9.r T5_7.r suffix9194 = some suffix9210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_9.r T5_7.r ([0, 2236312720972791806, 1416182394210308094, 6838383241006174, 6600528501673006, 2298676899873099774, 1694851313824419838, 6416316117392950, 6213594432740782, 2251807462263160310, 419819925493172698, 5347713334553322, 3026426528424524958, 2359893483211713774, 617248232982883146, 121605786176707678] ++ tail) = some tail from by
      intro tail
      rfl) suffix9210
  | decide +kernel

theorem ok_root_1_9_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_9.v).add T5_7.v) T1_1 T2_10 T3_1 T4_9 T5_7 suffix7029 = some suffix9210 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_10 T3_1 T4_9 T5_7 suffix7030 = some suffix9210
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8471)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7143)
            · exact ok_root_1_9_7_b0
            · exact ok_root_1_9_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
            · exact ok_root_1_9_7_b2
            · exact ok_root_1_9_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7442)
            · exact ok_root_1_9_7_b4
            · exact ok_root_1_9_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7747)
            · exact ok_root_1_9_7_b6
            · exact ok_root_1_9_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7833)
            · exact ok_root_1_9_7_b8
            · exact ok_root_1_9_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7866)
            · exact ok_root_1_9_7_b10
            · exact ok_root_1_9_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8177)
            · exact ok_root_1_9_7_b12
            · exact ok_root_1_9_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8464)
            · exact ok_root_1_9_7_b14
            · exact ok_root_1_9_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8721)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8483)
            · exact ok_root_1_9_7_b16
            · exact ok_root_1_9_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
            · exact ok_root_1_9_7_b18
            · exact ok_root_1_9_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_1_9_7_b20
            · exact ok_root_1_9_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8720)
            · exact ok_root_1_9_7_b22
            · exact ok_root_1_9_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8728)
            · exact ok_root_1_9_7_b24
            · exact ok_root_1_9_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8738)
            · exact ok_root_1_9_7_b26
            · exact ok_root_1_9_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_1_9_7_b28
            · exact ok_root_1_9_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9194)
            · exact ok_root_1_9_7_b30
            · exact ok_root_1_9_7_b31

theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix9210 = some suffix9262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_8 ([0, 0, 0, 21, 6371165612706846, 21, 5887285906779558, 6301242975361634, 6740944236694290, 0, 6573801029598146, 5143955791417222, 6002227234929434, 6565039329774562, 473008031831080958, 5628448998800378, 6318791414955238, 6266173878939358, 1657727509325880974, 0, 5162185095572226, 21, 454871039254932450, 5425826751114942, 5641807110199666, 5641661148379610, 6204602125748818, 1657332053997398218, 4555980049496058, 5329795335153970, 5557965656730586, 6143219131288678, 2143720349238078622, 0, 1170943078902115218, 373902804674441214, 5100941853694514, 5118362358430354, 5817625429990186, 1576266907658144610, 1139417752007151302, 112598046201133826, 5294352233724982, 1936555032948599066, 1756411099460111042, 698065938233317514, 4564681279838738, 4678764251437722, 17, 716080250491083338, 463878443909254318, 4863765067796206] ++ tail) = some tail from by
      intro tail
      rfl) suffix9262
  | decide +kernel

theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix9262 = some suffix9262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9262
  | decide +kernel

theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix9262 = some suffix9262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9262
  | decide +kernel

theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix9262 = some suffix9262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9262
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix7002 = some suffix9262 := by
  have h12 : allH [] run_root_1_9 suffix9262 = some suffix9262 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

theorem ok_root_1_10 : run_root_1 T4_10 suffix9262 = some suffix9266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 0, 1362228503466229758, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9266
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix9266 = some suffix9268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([1651064793177529766, 1624008418970836142] ++ tail) = some tail from by
      intro tail
      rfl) suffix9268
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix31 = some suffix9268 := by
  have h12 : allH [] run_root_1 suffix9268 = some suffix9268 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_10.v).add T3_2.v).add v.v) T1_1 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix9268 = some suffix9268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9268
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix9268 = some suffix9270 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 6960915758697662] ++ tail) = some tail from by
      intro tail
      rfl) suffix9270
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix9270 = some suffix9353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 2278829200265506030, 0, 0, 608829333172760574, 834150910267715582, 6363696034221654, 1765463226358304766, 0, 211, 211, 15, 15, 15, 15, 15, 15, 211, 211, 211, 211, 15, 15, 15, 15, 959741148205854718, 257681543215873806, 0, 21, 21, 0, 211, 211, 15, 211, 15, 15, 211, 211, 211, 211, 15, 211, 21, 6011431155879470, 0, 2062655452036091638, 17, 0, 15, 15, 211, 15, 15, 15, 15, 211, 15, 211, 15, 15, 15, 17, 1459174480794783334, 0, 0, 211, 15, 15, 15, 15, 211, 211, 211, 15, 15, 15, 14735225338144622, 1143920266527414302, 905231120141864886, 5479629814328478, 0, 7179985650529986] ++ tail) = some tail from by
      intro tail
      rfl) suffix9353
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix9353 = some suffix9356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 2702166144670730250, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9356
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix9356 = some suffix9358 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([3242597567835065234, 3904678059728350214] ++ tail) = some tail from by
      intro tail
      rfl) suffix9358
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix9358 = some suffix9360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([2094180942650326478, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9360
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix9360 = some suffix9360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9360
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix9360 = some suffix9362 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9362
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix9362 = some suffix9507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 2137233934154301446, 1052377760115568678, 2325954362988482566, 1551591222579688238, 0, 6100002887692574, 0, 6090596581611178, 21, 5861992610445058, 5844245839034338, 5659897605362882, 5312572190192930, 5338745678796434, 0, 6618602203010442, 6486428988356330, 6943859681859418, 6776553735436330, 6460332515620386, 6328176522770266, 6838366493890538, 6679865272359066, 6442422677927818, 6662204534577250, 6126090208261330, 6495302432716426, 23956157185815374, 5862293233161554, 6425251231159738, 6310661662938882, 0, 6415905709144018, 21, 6679676595648682, 21, 21, 6248857175701546, 6195960442304690, 6565395980073226, 6494932880775514, 6389560287475746, 21, 21, 21, 6081886404703834, 6064131018192730, 6415965872232322, 21, 5826885556180658, 5809138784761770, 6231325135992802, 6187215905667202, 6134628401764114, 21, 6389568885839842, 21, 6565241864394850, 536623116055475206, 0, 5611398423500642, 5576068081145914, 4908089367025034, 0, 6302079991314098, 6161127955773386, 6750482650855554, 6565593204775186, 6336946795591642, 6591904392460474, 6170241473943362, 5994096560257090, 6689012777007410, 6468921883810210, 104774659764843562, 5585310733628890, 6223018225006186, 6099632614086538, 6319363191166882, 5286363762947674, 6038403132757794, 5888629318260762, 0, 6064216456214666, 6002532253276426, 6442319271467386, 6363060104313274, 6266492235880554, 6222443118336202, 6512670961547530, 21, 5870796823566578, 5782715785189746, 6319251127630322, 6204807638719026, 5532319485703970, 5505776646428674, 6020304710629458, 5958603327813858, 5958792398763874, 6257704724461618, 6213655615305882, 5206984277890962, 5154044594788466, 5774108503103698, 5694814967798106, 6117044470061194, 6046615688550634, 6257550247999786, 375166559837377190, 0, 6029230206293450, 21, 5180785506006146, 5224516812510746, 5730257482634794, 5721272436094786, 21, 5004812265174370, 0, 338209775080657798, 5383181075109170, 113144142392923634, 0, 58793058392601866, 4732081682650746, 5365331249567394, 5356346228193194, 5888475244599034, 5853187826759602, 4943256198444842, 4907882923169834, 301829134533678194, 130613072187209186, 17, 0, 5879065423837474, 6248449572800970, 21, 5650542696241874, 6213466829380018, 5650663391369578, 4529530831518410, 6327005002648186] ++ tail) = some tail from by
      intro tail
      rfl) suffix9507
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix9507 = some suffix9639 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 1885199714751252650, 0, 0, 7040324580014362, 7198868436695378, 6996404022221210, 6803002194343882, 6688721511700554, 7031639963244882, 0, 21, 6855563693668810, 21, 6697311781664866, 21, 6574226449602770, 6503754768750898, 6890773869083034, 21, 21, 21, 6846673555368650, 21, 0, 7172565713132042, 6943704521914922, 6917410405047002, 6715392734541890, 6548061131528410, 6961348222409218, 6601154842204434, 6407417893484930, 6899878247946970, 0, 6794059560720970, 6688420763163234, 7137012317559578, 7004993897978626, 6732478588049818, 21, 6732563979967202, 6591732274903786, 9, 6433566111373642, 6345493688088994, 6811677499800106, 6706021539134034, 6521467046238426, 21, 21, 6266526067227106, 6160861491452458, 6715006078212834, 6591740806159090, 6415991105206594, 6345562357250426, 6626934003030530, 826695618673683550, 6609487396744334, 6468544609950202, 0, 6231642955282018, 0, 6389680789763850, 21, 6169855664699250, 6125720664561714, 6547932777191538, 6477426728212714, 21, 13, 5549912032212650, 6002713010821042, 6512602836798050, 0, 5959058410034946, 6451450195900522, 5642519144314802, 6222871738784066, 0, 5897271152990194, 5844340093376674, 6354495838935298, 6275193738869106, 6213758661089242, 6169700953593946, 6442250811988202, 5576325317925002, 5514589608909098, 6108316677134770, 6028997455895058, 6029126514767938, 5967476646394034, 6363240325339402, 6301599088843090, 5031337639318994, 5075060431402778, 13, 5637786727471154, 13, 148697950699017874, 40541036354549682, 5163175418492930, 5162935051180250, 5818020466767970, 321369652895378478, 0, 6767774444698090, 6662084132682274, 6609547484789450, 6495043971168994, 6117001721420058, 5774314409777498, 5738889771063770, 6072866696206738, 0, 6512306450852410, 6099091606973250, 6477297576897458, 21, 6107914073475602, 21, 6424470334392946, 21, 5329743099493186, 5408744887233354, 5870565213326234, 5923195977386834, 6028809047378450, 6301359031552610, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9639
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix9639 = some suffix9643 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 6433720712350942, 0, 6310258186554314] ++ tail) = some tail from by
      intro tail
      rfl) suffix9643
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix9643 = some suffix9643 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9643
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9268 = some suffix9643 := by
  have h12 : allH [] run_root_2 suffix9643 = some suffix9643 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_10.v).add T3_3.v).add v.v) T1_1 T2_10 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix9643 = some suffix9643 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9643
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix9643 = some suffix9648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 6970900567477582, 7488848693094786, 359052116018349746, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9648
  | decide +kernel

noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_3.v).add T4_2.v).add v.v) T1_1 T2_10 T3_3 T4_2 v

theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix9648 = some suffix9648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9648
  | decide +kernel

theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix9648 = some suffix9648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9648
  | decide +kernel

theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix9648 = some suffix9648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9648
  | decide +kernel

theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix9648 = some suffix9648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9648
  | decide +kernel

theorem ok_root_3_2_4 : run_root_3_2 T5_4 suffix9648 = some suffix9652 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_4 ([0, 2765218509089467338, 3008412198073706962, 3197563841607272690] ++ tail) = some tail from by
      intro tail
      rfl) suffix9652
  | decide +kernel

theorem ok_root_3_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.l T4_2.l T5_5.l suffix9653 = some suffix9734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.l T4_2.l T5_5.l ([0, 1216974650833366806, 384639950996630870, 2017621202567827294, 0, 15, 15, 15, 15, 15, 15, 15, 15, 211, 211, 15, 15, 211, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 211, 15, 15, 1149376675949277086, 211, 15, 15, 1667422574286802366, 988139893015522250, 2341986151891103270, 0, 15, 15, 15, 15, 15, 15, 15, 15, 1540961032944013310, 831, 15, 15, 831, 831, 2135022500820439038, 15, 15, 15, 15, 15, 13, 15, 15, 15, 13, 933674485055368726, 15, 15, 13, 13, 1738855611134095358, 15, 474280934294474486, 1139709769177862142, 1032771268285140398, 1648889205736312326, 1603536551475711742, 807283425182510382, 1945986044798291366, 1289274138192628642, 1306861925503225214] ++ tail) = some tail from by
      intro tail
      rfl) suffix9734
  | decide +kernel

theorem ok_root_3_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_10.l T3_3.l T4_2.l T5_5.r suffix9734 = some suffix9862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_10.l T3_3.l T4_2.l T5_5.r ([0, 7172782166583930, 21, 0, 15, 15, 15, 15, 15, 15, 15, 15, 211, 211, 15, 211, 211, 211, 15, 15, 15, 211, 15, 15, 15, 15, 15, 15, 211, 15, 211, 211, 211, 15, 15, 0, 211, 1427, 15, 1427, 211, 211, 211, 211, 211, 15, 211, 241395576390175042, 7832489353135794, 0, 15, 15, 15, 15, 15, 831, 15, 15, 831, 831, 15, 15, 831, 831, 15, 831, 15, 15, 15, 15, 15, 831, 15, 15, 573887892536986774, 205120489059719922, 15, 15, 831, 831, 15, 15, 0, 831, 1427, 15, 1427, 831, 831, 831, 831, 1427, 1427, 211, 1427, 831, 1427, 831, 831, 7876633688823530, 15, 8461265144828774, 831, 8285549207803042, 15, 8646129261318662, 21, 7454592611665994, 1427, 34493876942035130, 21, 831, 1427, 6741833117715582, 5924156866858438, 7058054791309786, 258917392923356130, 7357499684366706, 410975453251082694, 6442560225732458, 6671714596571794, 21, 52191615985334778, 538105386751944938, 7586388213392882, 6152770182335710, 519589610194127762, 7058578978154762] ++ tail) = some tail from by
      intro tail
      rfl) suffix9862
  | decide +kernel

theorem ok_root_3_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.l T4_2.r T5_5.l suffix9862 = some suffix10015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.l T4_2.r T5_5.l ([0, 2783232181825277174, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 2954369263741283398, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 0, 15, 15, 15, 15, 15, 17, 15, 15, 17, 15, 17, 15, 15, 15, 15, 15, 15, 15, 15, 2305850779848215974, 17, 17, 2540038320829344990, 17, 17, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 2567060074205359270, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1846722091468361726, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 2044642800496020798, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10015
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
