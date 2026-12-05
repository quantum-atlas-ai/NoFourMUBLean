import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_08.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_4.l suffix880 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_4.l ([0, 4607664736768025486, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_8_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_4.r suffix885 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_11.r T5_4.r ([0, 3976686135682201938, 3562355043363634198, 3598383741632232186, 0, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 1147, 1147, 1147, 495, 495, 495, 495, 495, 495, 495, 1147, 1147, 1147, 1147, 0, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 2873304866682682878, 1147, 3170542218868522094, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 3053606640948354486, 495, 3323664254606900438, 4192858788930684722, 3652426954256710362, 3706470376437779026, 3332671667939400878, 3742499001960196386, 3458772260130487098, 21, 5, 4210872621455170322, 3288268110871665774, 21, 3598576826663836658, 21, 3413850308718107950, 21, 3526325958791666726] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_8_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_4.l suffix954 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_4.l ([0, 4510444937715642574, 0, 1147, 1147, 1147, 1147, 1147, 4347998804222185478, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 3335893179260990190, 3484673946989817134, 4578049805962672790, 0, 1147, 1147, 1147, 363, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 9, 9, 4460157751164685162, 9, 9, 3812074180068199598, 21, 4610033015007198254, 21, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 4034103769134861726, 4546665305521369558, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 4318959071035473758, 4608921181231807326, 4303581402673745826, 4608085660348753842, 4609214960853929466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_8_11_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.l suffix1066 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.l ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_8_11_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.r suffix1077 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.r ([2908342215502249962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_8_11_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.l suffix1078 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.l ([0, 1147, 1147, 495, 495, 1147, 1147, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 495, 495, 1147, 1147, 1147, 495, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_8_11_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.r suffix1111 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.r ([0, 1147, 1105135730566905854, 495, 495, 1147, 475308836892041214, 363, 880210749854269438, 1147, 1147, 1811229487682486270, 1147, 9, 1147, 1149934584038481918, 1147, 1721908449756847990, 495, 495, 1147, 1132490854762717182, 495, 495, 1147, 1147, 1147, 1147, 1325732642955747326, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_8_11_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.l suffix1142 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.l ([2908613764810604282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_8_11_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.r suffix1143 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.r ([142912624497307646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_8_11_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.l suffix1144 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.l ([0, 1147, 1147, 363, 363, 1147, 363, 363, 363, 1147, 1147, 363, 363, 1147, 1147, 363, 363, 1147, 1147, 363, 363, 1147, 1147, 363, 363, 1147, 1147, 1147, 363, 1147, 1147, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_8_11_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.r suffix1177 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.r ([0, 1147, 7541079521111942, 363, 363, 8099132935851278, 7848599188303382, 363, 363, 1147, 9, 363, 363, 9, 7506032294711030, 363, 363, 1147, 574642360282497022, 363, 1147, 8089779485953846, 25783455733047294, 363, 363, 1147, 799374221616152574, 363, 1147, 1147, 1, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_8_11_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.l suffix1210 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_11_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.r suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_11_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.l suffix1211 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.l ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_8_11_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.r suffix1223 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.r ([2171570070785499134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_8_11_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.l suffix1224 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_8_11_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.r suffix1225 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_8_11_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.l suffix1226 = some suffix1246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.l ([0, 1147, 1147, 363, 9, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1246
  | decide +kernel

theorem ok_root_8_11_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.r suffix1246 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.r ([0, 9, 363, 9, 9, 363, 363, 1147, 9, 1, 1147, 1147, 1147, 1147, 363, 363, 1147, 1147, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_8_11_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.l suffix1265 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.l ([4610692700084383590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_8_11_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.r suffix1266 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.l T5_4.r.r ([3498401032432525306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_8_11_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.l suffix1267 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.l ([0, 1147, 1147, 1147, 495, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_11_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.r suffix1297 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.l.r T5_4.r.r ([0, 1147, 5, 495, 495, 1147, 1704289308841615078, 495, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_8_11_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.l suffix1319 = some suffix1320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.l ([3611337240284602366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1320
  | decide +kernel

theorem ok_root_8_11_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.r suffix1320 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.l T5_4.r.r ([1272673227436638206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_8_11_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.l suffix1321 = some suffix1348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.l ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1348
  | decide +kernel

theorem ok_root_8_11_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.r suffix1348 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.l.r T5_4.r.r ([0, 1147, 1150830090729299918, 1147, 1147, 1147, 1147, 917011951027011582, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_8_11_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.l suffix1371 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.l ([4443062071928082390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_8_11_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.r suffix1372 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_8_11_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.l suffix1372 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.l ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_8_11_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.r suffix1381 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.l.r T5_4.r.r ([4064492135695630334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_8_11_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.l suffix1382 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.l ([3574253878324060158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_8_11_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.r suffix1383 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_8_11_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.l suffix1383 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.l ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_8_11_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.r suffix1402 = some suffix1416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.l.r T5_4.r.r ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1416
  | decide +kernel

theorem ok_root_8_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_11.l T5_4.r suffix1065 = some suffix1416 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_11.l T5_4.r suffix1066 = some suffix1416
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_8_11_4_b5_b0
            · exact ok_root_8_11_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
            · exact ok_root_8_11_4_b5_b2
            · exact ok_root_8_11_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
            · exact ok_root_8_11_4_b5_b4
            · exact ok_root_8_11_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_8_11_4_b5_b6
            · exact ok_root_8_11_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_8_11_4_b5_b8
            · exact ok_root_8_11_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_8_11_4_b5_b10
            · exact ok_root_8_11_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_8_11_4_b5_b12
            · exact ok_root_8_11_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
            · exact ok_root_8_11_4_b5_b14
            · exact ok_root_8_11_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1266)
            · exact ok_root_8_11_4_b5_b16
            · exact ok_root_8_11_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_8_11_4_b5_b18
            · exact ok_root_8_11_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_8_11_4_b5_b20
            · exact ok_root_8_11_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
            · exact ok_root_8_11_4_b5_b22
            · exact ok_root_8_11_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
            · exact ok_root_8_11_4_b5_b24
            · exact ok_root_8_11_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_8_11_4_b5_b26
            · exact ok_root_8_11_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
            · exact ok_root_8_11_4_b5_b28
            · exact ok_root_8_11_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_8_11_4_b5_b30
            · exact ok_root_8_11_4_b5_b31

theorem ok_root_8_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_4.l suffix1416 = some suffix1625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_11.r T5_4.l ([0, 4167643790770212870, 0, 1147, 1147, 1147, 1147, 1147, 363, 1147, 363, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 4608218375300272142, 3708997401541660678, 0, 1147, 363, 1147, 363, 1147, 363, 363, 363, 1147, 363, 1147, 363, 1147, 363, 1147, 363, 1147, 363, 1147, 363, 1147, 363, 1147, 363, 1147, 1147, 1147, 363, 1147, 363, 1147, 363, 3690745646319996934, 0, 1147, 363, 363, 3290285996531888134, 363, 3389206884571926534, 363, 1147, 363, 363, 3416044193309290502, 363, 363, 1147, 363, 1147, 3492877293652897798, 363, 21, 363, 1147, 363, 1147, 1147, 363, 363, 4436053643617969698, 4427046170227672218, 4068143003724673646, 0, 1147, 363, 1147, 363, 9, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 0, 363, 4418637199306395654, 363, 363, 9, 1147, 1147, 363, 363, 1147, 4607295991483683182, 21, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 21, 4537368367840120838, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 0, 1147, 1147, 1147, 1147, 3978975340720414726, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 21, 21, 4607997931716158642, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 0, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1625
  | decide +kernel

theorem ok_root_8_11_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix1626 = some suffix1659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l ([0, 495, 495, 495, 363, 363, 363, 363, 363, 1147, 1147, 1147, 1147, 363, 363, 363, 363, 495, 495, 495, 495, 363, 363, 363, 363, 1147, 1147, 1147, 495, 1147, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1659
  | decide +kernel

theorem ok_root_8_11_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix1659 = some suffix1692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r ([0, 495, 495, 495, 495, 363, 363, 363, 363, 1147, 2422962865205075966, 495, 2936355261398908286, 363, 363, 363, 363, 495, 495, 495, 495, 363, 495, 363, 363, 495, 1147, 495, 495, 363, 1147, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1692
  | decide +kernel

theorem ok_root_8_11_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix1692 = some suffix1723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l ([0, 495, 495, 21, 495, 363, 363, 363, 363, 1147, 1147, 21, 4093779841522763322, 363, 363, 363, 363, 495, 495, 495, 363, 363, 1147, 363, 1147, 1147, 1147, 363, 363, 1147, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1723
  | decide +kernel

theorem ok_root_8_11_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix1723 = some suffix1756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r ([0, 495, 495, 495, 495, 363, 363, 363, 363, 1147, 3260614185621109698, 3751506321574602890, 3472283196418062978, 363, 363, 363, 363, 495, 495, 495, 495, 363, 363, 363, 363, 495, 495, 3814556411993381226, 3553347711057468202, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1756
  | decide +kernel

theorem ok_root_8_11_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix1756 = some suffix1789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1789
  | decide +kernel

theorem ok_root_8_11_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix1789 = some suffix1822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1822
  | decide +kernel

theorem ok_root_8_11_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix1822 = some suffix1855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1855
  | decide +kernel

theorem ok_root_8_11_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix1855 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

theorem ok_root_8_11_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix1888 = some suffix1911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l ([0, 1147, 1147, 1147, 1147, 1147, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1911
  | decide +kernel

theorem ok_root_8_11_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix1911 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r ([2990398456482864774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_8_11_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix1912 = some suffix1913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l ([3859592694915237994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1913
  | decide +kernel

theorem ok_root_8_11_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix1913 = some suffix1914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r ([3386714820392754066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1914
  | decide +kernel

theorem ok_root_8_11_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix1914 = some suffix1947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 363, 1147, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1947
  | decide +kernel

theorem ok_root_8_11_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix1947 = some suffix1980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1980
  | decide +kernel

theorem ok_root_8_11_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix1980 = some suffix2013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2013
  | decide +kernel

theorem ok_root_8_11_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix2013 = some suffix2046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2046
  | decide +kernel

theorem ok_root_8_11_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix2046 = some suffix2077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l ([0, 495, 495, 495, 495, 1147, 495, 495, 495, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 495, 495, 1147, 1147, 1147, 495, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2077
  | decide +kernel

theorem ok_root_8_11_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix2077 = some suffix2110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 1147, 495, 495, 1147, 1147, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2110
  | decide +kernel

theorem ok_root_8_11_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix2110 = some suffix2131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l ([0, 495, 495, 1147, 495, 1147, 495, 1147, 1147, 1147, 1147, 1147, 1147, 495, 1147, 495, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2131
  | decide +kernel

theorem ok_root_8_11_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix2131 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r ([0, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 3625405082163518426, 363, 495, 1147, 495, 495, 495, 495, 495, 495, 495, 495, 495, 1147, 1147, 1147, 21, 1147, 495, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_8_11_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix2164 = some suffix2197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l ([0, 1147, 363, 363, 363, 363, 363, 363, 363, 1147, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2197
  | decide +kernel

theorem ok_root_8_11_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix2197 = some suffix2230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r ([0, 363, 495, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 495, 495, 1147, 1147, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2230
  | decide +kernel

theorem ok_root_8_11_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix2230 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l ([0, 363, 363, 1147, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 363, 1147, 363, 1147, 1147, 1147, 1147, 1147, 363, 1147, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_8_11_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix2263 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 495, 495, 495, 495, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_8_11_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix2296 = some suffix2317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2317
  | decide +kernel

theorem ok_root_8_11_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix2317 = some suffix2340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r ([0, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2340
  | decide +kernel

theorem ok_root_8_11_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix2340 = some suffix2341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l ([3877606531856742978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2341
  | decide +kernel

theorem ok_root_8_11_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix2341 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r ([3508311517332421814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_8_11_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix2342 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l ([0, 1147, 1147, 1147, 363, 1147, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 363, 1147, 1147, 1147, 1147, 1147, 1147, 1147, 1147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_8_11_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix2375 = some suffix2408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r ([0, 363, 1147, 363, 363, 363, 363, 363, 363, 1147, 1147, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 363, 363, 1147, 1147, 1147, 1147, 1147, 1147, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2408
  | decide +kernel

theorem ok_root_8_11_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix2408 = some suffix2440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l ([0, 363, 363, 1147, 363, 363, 363, 363, 363, 1147, 363, 1147, 363, 363, 363, 363, 363, 1147, 1147, 1147, 1147, 1147, 363, 1147, 363, 1147, 1147, 1147, 1147, 363, 1147, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2440
  | decide +kernel

theorem ok_root_8_11_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix2440 = some suffix2473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 1147, 1147, 1147, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2473
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
