import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_05.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.l T4_5.r T5_10.l suffix978 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.l T4_5.r T5_10.l ([0, 313045977533511970, 5, 7030073240451250, 665347094923441538, 338875087266511770, 5, 6035565845519106, 655538807805835154, 492926731900942818, 0, 5, 5, 5, 5, 591474490446182390, 0, 5, 287, 5, 1155, 5, 287, 287, 5, 5, 1337566967791178534, 5, 287, 287, 5, 1155, 1607782756563849902, 5, 5, 287, 287, 629841441631237714, 5, 7206106191092306, 440347570166822882, 1720821409413855954, 0, 1155, 1155, 1155, 1155, 1155, 5, 1155, 1155, 5, 5, 1155, 5, 1155, 1155, 1155, 5, 140967486097980838, 5, 0, 1155, 1155, 6378059347016814, 5, 1155, 1155, 6545305306348530, 7055383910636178, 1155, 1155, 1155, 1155, 1155, 5814998231735758, 1155, 1155, 1155, 6087951418891598, 87873980903455578, 1155, 287, 6316765734403222, 1155, 1155, 1155, 4974945871855614, 1155, 1155, 1155, 1155, 1155, 0, 1155, 1155, 5, 287, 1155, 1155, 5, 1155, 1155, 1155, 1155, 283, 283, 283, 283, 1155, 1155, 1155, 5, 287, 283, 1155, 1155, 1155, 283, 1155, 1155, 283, 283, 283, 283, 6299602634087542, 394506070850009594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_8_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.l T4_5.r T5_10.r suffix1105 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.l.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.l T4_5.r T5_10.r ([0, 5, 5, 1408523819252970562, 2120788588017603262, 1769754279561654694, 0, 1155, 5, 1155, 5, 0, 1155, 5, 1155, 5, 5, 1155, 5, 283, 1155, 283, 5, 1155, 5, 5, 287, 2157221868345930158, 5, 5, 1155, 1155, 1155, 5, 283, 283, 283, 283, 2499477323863027750, 1151977085393172202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_8_5_10_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1146 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l ([357723082909020326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_8_5_10_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1147 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r ([1948566096616558598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_8_5_10_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1148 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l ([6925104550041098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_8_5_10_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1149 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r ([809572827144384878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_8_5_10_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1150 = some suffix1151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l ([24966901201203206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1151
  | decide +kernel

theorem ok_root_8_5_10_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1151 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r ([1759520491329114118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_8_5_10_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1152 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l ([7118661654975962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel

theorem ok_root_8_5_10_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1153 = some suffix1154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r ([413414518710857934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1154
  | decide +kernel

theorem ok_root_8_5_10_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1154 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l ([716079594724611626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_8_5_10_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1155 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r ([0, 1155, 1, 1155, 1155, 719161189262685194, 1, 183, 183, 183, 183, 183, 183, 183, 183, 183, 183, 287, 287, 183, 183, 287, 287, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_8_5_10_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1186 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l ([5605958482384146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_8_5_10_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1187 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r ([0, 1155, 1155, 1155, 5, 457925790651119098, 917904383725794182, 277781646634121018, 665570682884584754, 1155, 1155, 1155, 1155, 1155, 728176725107668346, 106081602106292498, 511986204762175186, 287, 287, 287, 287, 287, 287, 287, 287, 1155, 183, 1155, 1155, 183, 183, 1155, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_8_5_10_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1220 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l ([5021233380414650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_8_5_10_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1221 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r ([1587662151864340486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_8_5_10_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1222 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l ([6194660292089946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_8_5_10_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1223 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.l T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r ([6938459372888222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_8_5_10_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l suffix1224 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_8_5_10_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r suffix1237 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.l T5_10.l.r ([1961124121352298686] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_8_5_10_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l suffix1238 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_8_5_10_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r suffix1267 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.l T4_5.l.r T5_10.l.r ([925678836689367170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_8_5_10_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l suffix1268 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.l ([1533304147320054126] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

theorem ok_root_8_5_10_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r suffix1269 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.l T5_10.l.r ([2425930713269682182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_8_5_10_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l suffix1270 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.l ([7014100264858906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_8_5_10_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r suffix1271 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.l.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.l T3_8.r.r T4_5.l.r T5_10.l.r ([1061951337060028422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_8_5_10_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l suffix1272 = some suffix1301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 1155, 183, 287, 183, 183, 287, 183, 287, 287, 287, 287, 287, 287, 287, 287, 183, 287, 287, 183, 287, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1301
  | decide +kernel

theorem ok_root_8_5_10_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r suffix1301 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.l T5_10.l.r ([0, 183, 183, 287, 287, 183, 183, 287, 183, 183, 183, 183, 183, 183, 183, 183, 183, 287, 287, 287, 287, 287, 183, 287, 287, 183, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_8_5_10_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l suffix1334 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 1155, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_8_5_10_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r suffix1367 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.l.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.l T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 183, 183, 283, 283, 183, 183, 283, 283, 287, 287, 287, 283, 287, 287, 287, 287, 287, 183, 283, 283, 183, 183, 283, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_8_5_10_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l suffix1400 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.l ([1711376464917284354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_8_5_10_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r suffix1401 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.l.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.l T5_10.l.r ([0, 287, 287, 287, 287, 183, 183, 183, 183, 183, 183, 287, 287, 287, 287, 287, 287, 183, 183, 183, 183, 183, 183, 183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_8_5_10_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l suffix1425 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.l.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.l ([0, 287, 287, 287, 287, 287, 287, 287, 1291, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_8_5_10_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r suffix1450 = some suffix1483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.r.r.v).add T3_8.r.r.v).add T4_5.l.r.v).add T5_10.l.r.v) T1_6.r.r T2_5.r.r T3_8.r.r T4_5.l.r T5_10.l.r ([0, 287, 287, 287, 287, 287, 287, 287, 287, 183, 183, 287, 287, 287, 183, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 183, 183, 287, 283, 287, 183, 287, 287] ++ tail) = some tail from by
      intro tail
      rfl) suffix1483
  | decide +kernel

theorem ok_root_8_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.r T4_5.l T5_10.l suffix1145 = some suffix1483 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.r T3_8.r T4_5.l T5_10.l suffix1146 = some suffix1483
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1147)
            · exact ok_root_8_5_10_b28_b0
            · exact ok_root_8_5_10_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_8_5_10_b28_b2
            · exact ok_root_8_5_10_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
            · exact ok_root_8_5_10_b28_b4
            · exact ok_root_8_5_10_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
            · exact ok_root_8_5_10_b28_b6
            · exact ok_root_8_5_10_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_8_5_10_b28_b8
            · exact ok_root_8_5_10_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
            · exact ok_root_8_5_10_b28_b10
            · exact ok_root_8_5_10_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
            · exact ok_root_8_5_10_b28_b12
            · exact ok_root_8_5_10_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_8_5_10_b28_b14
            · exact ok_root_8_5_10_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_8_5_10_b28_b16
            · exact ok_root_8_5_10_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_8_5_10_b28_b18
            · exact ok_root_8_5_10_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
            · exact ok_root_8_5_10_b28_b20
            · exact ok_root_8_5_10_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
            · exact ok_root_8_5_10_b28_b22
            · exact ok_root_8_5_10_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
            · exact ok_root_8_5_10_b28_b24
            · exact ok_root_8_5_10_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
            · exact ok_root_8_5_10_b28_b26
            · exact ok_root_8_5_10_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
            · exact ok_root_8_5_10_b28_b28
            · exact ok_root_8_5_10_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_8_5_10_b28_b30
            · exact ok_root_8_5_10_b28_b31

theorem ok_root_8_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.r T4_5.l T5_10.r suffix1483 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.r T4_5.l T5_10.r ([0, 1, 1859245645541969926, 1, 2380198928784171014, 0, 1, 5, 1, 1255718074259075878, 1, 5, 5, 1161160117270344462, 1, 899810438252852426, 1155, 1, 1155, 1751897430032199934, 1, 1220217458820903454, 1, 1155, 2004002183644467206, 1155, 1544537921166504406, 183, 1, 1155, 1445449984886436286, 2408605120116125702, 1, 1471724508296237062, 1, 1, 2345626184180674566, 1, 1, 2138407850881318918, 0, 287, 287, 183, 183, 183, 183, 183, 183, 287, 287, 287, 287, 183, 183, 183, 183, 183, 183, 183, 1, 0, 287, 1, 287, 2139207418598895766, 287, 287, 287, 287, 183, 1155, 283, 1155, 183, 183, 283, 1155, 287, 287, 287, 287, 287, 287, 287, 287, 183, 287, 283, 283, 183, 183, 283, 283, 2813912026507591686, 0, 183, 183, 287, 183, 183, 183, 183, 0, 287, 287, 287, 287, 287, 287, 183, 183, 287, 287, 183, 183, 287, 1643811150875103286, 287, 287, 287, 287, 287, 287, 287, 183, 183, 183, 287, 183, 183, 287, 287, 2642740125266444294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel

theorem ok_root_8_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.r T4_5.r T5_10.l suffix1617 = some suffix1745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_6.r T2_5.r T3_8.r T4_5.r T5_10.l ([0, 7144568637708362, 260124421203686706, 7931784436004106, 6422860150651442, 223404521743710010, 7398659096181026, 21, 7355108371035898, 7074731991292034, 412579614947275794, 7267799411423650, 8072512436942722, 7197886143330314, 8196293629219882, 7905507364476754, 0, 1155, 287, 21, 7125872913807930, 287, 287, 21, 1155, 1155, 6026224614251830, 1155, 1155, 287, 6580386783730602, 287, 287, 6501586716687366, 287, 287, 287, 21, 287, 1155, 283, 5626122732985934, 1155, 287, 287, 5868113962057118, 287, 0, 287, 283, 223826428821502066, 602608274381993618, 287, 287, 287, 287, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 287, 283, 287, 283, 287, 283, 283, 283, 283, 283, 283, 283, 283, 283, 6607697893292906, 7363835031624074, 0, 287, 287, 1291, 287, 287, 287, 287, 287, 287, 287, 287, 0, 287, 287, 287, 287, 287, 287, 287, 287, 283, 1291, 283, 287, 287, 1291, 1291, 287, 287, 287, 287, 287, 287, 287, 287, 283, 283, 283, 283, 287, 287, 287, 283, 21, 7390472636561666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1745
  | decide +kernel

theorem ok_root_8_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.r T4_5.r T5_10.r suffix1745 = some suffix1826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_6.r T2_5.r T3_8.r T4_5.r T5_10.r ([0, 1071370393547174430, 1052853956981552102, 1769568343385174254, 683655690790630278, 1472374886117666934, 1373516814973137134, 792305683021165778, 963750942195314742, 377974629341328498, 0, 287, 1688847103758725598, 5, 5, 287, 1589767937818677694, 846225003878806730, 5, 283, 283, 283, 283, 283, 283, 283, 283, 283, 287, 283, 1625796777493639878, 283, 287, 283, 287, 283, 283, 283, 283, 283, 283, 283, 283, 2193162378386690054, 737751636226602634, 1490486014894928838, 0, 287, 287, 287, 1089762560015594278, 287, 1373595190253424998, 639015509467067578, 283, 1247326871427740286, 283, 283, 287, 1143726522272576102, 1291, 855232057356317794, 287, 287, 287, 287, 287, 287, 287, 287, 283, 283, 283, 283, 283, 287, 283, 283, 1913825007289151494, 305476595638859306, 1134728170356863822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1826
  | decide +kernel

theorem ok_root_8_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_8.v).add T4_5.v).add T5_10.v) T1_6 T2_5 T3_8 T4_5 T5_10 suffix458 = some suffix1826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_5 T3_8 T4_5 T5_10 suffix459 = some suffix1826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
            · exact ok_root_8_5_10_b0
            · exact ok_root_8_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
            · exact ok_root_8_5_10_b2
            · exact ok_root_8_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
            · exact ok_root_8_5_10_b4
            · exact ok_root_8_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
            · exact ok_root_8_5_10_b6
            · exact ok_root_8_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
            · exact ok_root_8_5_10_b8
            · exact ok_root_8_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix485)
            · exact ok_root_8_5_10_b10
            · exact ok_root_8_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_8_5_10_b12
            · exact ok_root_8_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
            · exact ok_root_8_5_10_b14
            · exact ok_root_8_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_8_5_10_b16
            · exact ok_root_8_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_8_5_10_b18
            · exact ok_root_8_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
            · exact ok_root_8_5_10_b20
            · exact ok_root_8_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
            · exact ok_root_8_5_10_b22
            · exact ok_root_8_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_8_5_10_b24
            · exact ok_root_8_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_8_5_10_b26
            · exact ok_root_8_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
            · exact ok_root_8_5_10_b28
            · exact ok_root_8_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
            · exact ok_root_8_5_10_b30
            · exact ok_root_8_5_10_b31

theorem ok_root_8_5_11 : run_root_8_5 T5_11 suffix1826 = some suffix1830 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_11 ([0, 3110362291987513350, 2912230434361049094, 2660710070772707334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1830
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix398 = some suffix1830 := by
  have h12 : allH [] run_root_8_5 suffix1830 = some suffix1830 := rfl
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

theorem ok_root_8_6 : run_root_8 T4_6 suffix1830 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 0, 6924459189296222, 7109624607087170, 8274290050775242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix1835 = some suffix1837 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([6552484834413026, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1837
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1837 = some suffix1839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 5338659443341906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1839
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix288 = some suffix1839 := by
  have h12 : allH [] run_root_8 suffix1839 = some suffix1839 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_5.v).add T3_9.v).add v.v) T1_6 T2_5 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1839 = some suffix1841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1841
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1841 = some suffix1841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1841
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1841 = some suffix1843 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([2098058452011548678, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1843
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1843 = some suffix1845 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 3826909580768718854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1845
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix1845 = some suffix1848 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0, 2307869493829050374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1848
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix1848 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 6064097253247050, 0, 0, 7487565598741158, 890849693011251206, 2434366184622104582, 6063680968722450, 0, 1291, 1291, 287, 287, 287, 287, 287, 287, 287, 287, 287, 0, 1300614256923332614, 1, 0, 1, 1291, 1, 287, 287, 287, 287, 287, 287, 287, 1, 287, 1, 1, 1858982141445791750, 0, 8081970583688250, 21, 0, 1291, 1291, 1291, 287, 287, 287, 287, 287, 287, 287, 287, 1291, 21, 21, 0, 359484624772002582, 684439890716110854, 0, 1291, 1053645768084156998, 1291, 765133719563400274, 287, 287, 287, 287, 287, 287, 287, 287, 287, 1291, 1291, 1291, 1688530805920903174, 8239192316212706, 774466709024142038, 44822719023280190, 0, 2192230423301533702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix1931 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 7777955953661922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix1933 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix1933 = some suffix1937 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([0, 7804704884242082, 0, 8108066435749650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1937
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix1937 = some suffix2069 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 0, 7391855439386234, 7277708135658858, 7655497921738010, 7752357764265186, 7638275153392382, 7647212795925134, 21, 7373636641077042, 21, 7242047416415746, 21, 7814041555883786, 7691132694951298, 7330102525319002, 0, 7137142303454602, 0, 7286959050953754, 7234311132271626, 6969862001178122, 7612302173214442, 7638801827927834, 7295316889114594, 7269005726603298, 224228681059398978, 0, 6838487407449202, 6979431171969446, 6847627089908102, 366924405667598342, 402750986994487302, 5, 6715101939356714, 5, 6390016158593510, 24131864633536982, 7119790207784506, 7075904114554450, 6926422425228522, 6838547310515458, 7357413417530626, 7322331923428642, 7076187935019734, 6961950260769510, 6952492859668226, 6776717187642874, 6671258501985802, 7093213126293098, 7014134054303378, 6847163308463290, 6706528815535314, 0, 7304868330673466, 6856517244326646, 6935063538710210, 6539514625094890, 7338443494635410, 0, 6547624185796074, 6240104720561194, 5, 21, 6899441650104170, 6793957169502106, 6679771429107226, 6503935426156090, 21, 6354161519449922, 0, 6301719734081122, 7304164706293498, 8091238028154746, 791690960902051994, 0, 7339571963762554, 7163736246056546, 7137425159001730, 7647529369114418, 7682816543668082, 7392589098972530, 7366295112136106, 21, 21, 6970187923658530, 7374618947155954, 7374696059492402, 7163667610408594, 7110968210757314, 9, 7638716113008434, 7682782217484162, 21, 7207570514368490, 7603274051066114, 7664915144915298, 7409846201825234, 7427515500197906, 0, 7744500511750082, 7348805762127330, 7375313981617706, 7374781715642498, 7049489881192186, 6996807598511938, 7735652937816026, 7436388659427434, 7471667202103514, 21, 7497004610558106, 0, 21, 21, 21, 7136987164350650, 6996353082439522, 6917256864110490, 21, 6758738437576762, 21, 7225051031197834, 21, 0, 7093066652678418, 6811772349954010, 6618061011720330, 7198731291302114, 7181207589919058, 7005054333786434, 0, 1462072176838686746] ++ tail) = some tail from by
      intro tail
      rfl) suffix2069
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix2069 = some suffix2214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([7409405371459098, 0, 295631607832408070, 7004973920842802, 7189781506397706, 7541857105318814, 21, 7163225991878234, 6917266317931738, 0, 0, 1, 294277533954682886, 411063303993815102, 87798200299065438, 204707072598528206, 6557004016989362, 6389981312070850, 6530804909609646, 6302235323396774, 132262450979369054, 285094567257026750, 0, 321624740991004982, 15036884518433462, 428915086241812782, 0, 5827100950884862, 21, 6389775463978114, 6126004359353482, 6003099860587126, 32633408999912038, 21, 5985009307063794, 212407365515867418, 7031614898239018, 0, 6979147376645418, 6900059765011786, 7120125341340542, 7032258757882782, 15810974879461630, 132719847170535782, 6847085839554058, 6750406067050018, 6477907790279906, 6926370944300290, 6803320039077154, 6627570388513550, 6407788280214294, 7401350823859618, 7383844348491226, 7146470645535686, 7049807969055734, 21, 7022938670077714, 6899836594353666, 6803156813461018, 7207665196676746, 7163761890039490, 6970359948997906, 6856096538473778, 0, 6926817159877582, 24853357621310474, 240612724122227166, 6644947372996162, 6653880846415178, 6513263491413378, 6144034313524022, 113984169092010902, 7357541733971490, 7357653101229698, 6935553089770546, 6821315360994426, 6970239312344890, 6697689529480762, 7102274970531586, 7049592696239962, 6706657345811818, 6548439206442418, 0, 267176925653283110, 6671559401575214, 6451777293284150, 744470524813193646, 6758798810281866, 0, 21, 6627157811263186, 21, 6354659500922314, 6776631355373090, 6627183614703178, 6486601055655074, 6249218213319850, 21, 6486257323857714, 6380850463053266, 6108274683860458, 21, 21, 21, 6688730403722938, 7057985770870594, 6987685628786554, 6829459377608210, 6697603814585914, 21, 21, 6846810894342154, 21, 6565507951335178, 0, 6442560100275834, 6231556871558842, 5941483815072970, 5585388085089530, 6257636189615986, 5756551272519194, 6829424682268594, 6548078764439258, 6899801882204090, 6794334514370586, 6521767786468978, 6301977054672570, 6723725637744730, 6574260666865858, 6345691491661642, 6064310970783650, 0, 6108704382169758, 5713043480597126, 5585251090617402, 6548216606119066, 6302046252307618, 21, 6169924577285578, 4802604978550250, 0, 970125321682548122, 1648326257214870562, 293305194924472770, 1594282074463942786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2214
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1839 = some suffix2214 := by
  have h12 : allH [] run_root_9 suffix2214 = some suffix2214 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add v.v) T1_6 T2_5 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix2214 = some suffix2226 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([0, 2036835849410600966, 2828268270344643470, 4580572291784589686, 0, 4499780631497990150, 4607347795050070646, 3062454870639732506, 4174843369213363706, 3904627270855206858, 4273923006262814138, 4609295484176793710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2226
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix2226 = some suffix2229 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([4205000119850229766, 4139448783327707142, 3897946895139897350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2229
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix2229 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([3826645181178994694, 4277993041868316950, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix2232 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix2232 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix2232 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix2232 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([274716810461594434] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix2233 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([8265383772129410, 7984020581763482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix2235 = some suffix2237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([1633869887215565218, 1724135393884580306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2237
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix2237 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 0, 1319550470053320658, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

noncomputable def run_root_10_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_10.v).add v.v) T1_6 T2_5 T3_10 T4_10 v

theorem ok_root_10_10_0 : run_root_10_10 T5_0 suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_10_1 : run_root_10_10 T5_1 suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_10_2 : run_root_10_10 T5_2 suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_10_10_3 : run_root_10_10 T5_3 suffix2241 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
