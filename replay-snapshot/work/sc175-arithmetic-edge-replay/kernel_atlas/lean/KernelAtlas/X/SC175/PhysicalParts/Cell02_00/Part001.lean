import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_00.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_6_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix1087 = some suffix1120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 4304271369166061054, 4384957930945412318, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1120
  | decide +kernel

theorem ok_root_1_6_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix1120 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r ([0, 311, 4608818783301007586, 311, 4608862918317824122, 311, 17, 311, 311, 4483632502963592106, 4591296682067253850, 4609830058025589682, 767, 4287431553052290866, 311, 4607293045044251378, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 767, 311, 623, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_1_6_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix1152 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 9, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_1_6_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix1184 = some suffix1217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 767, 311, 311, 311, 311, 311, 767, 767, 767, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1217
  | decide +kernel

theorem ok_root_1_6_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix1217 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l ([4609188553765903018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_1_6_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix1218 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r ([4608766341749995794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_1_6_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix1219 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l ([4609338482266134962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_1_6_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix1220 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r ([4608925092138252218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_1_6_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix1221 = some suffix1254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1254
  | decide +kernel

theorem ok_root_1_6_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix1254 = some suffix1287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1287
  | decide +kernel

theorem ok_root_1_6_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix1287 = some suffix1320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1320
  | decide +kernel

theorem ok_root_1_6_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix1320 = some suffix1353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1353
  | decide +kernel

theorem ok_root_1_6_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix1353 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l ([4609742277559123070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_1_6_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix1354 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r ([4609284829744757466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_1_6_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix1355 = some suffix1356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l ([4609918637187423138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1356
  | decide +kernel

theorem ok_root_1_6_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix1356 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r ([4609461223783143826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_1_6_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix1357 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_1_6_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix1390 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_1_6_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix1423 = some suffix1456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1456
  | decide +kernel

theorem ok_root_1_6_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix1456 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_1_6_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_4.r suffix962 = some suffix1489 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_0.l T3_1.l T4_6.l T5_4.r suffix963 = some suffix1489
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_1_6_4_b17_b0
            · exact ok_root_1_6_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_1_6_4_b17_b2
            · exact ok_root_1_6_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_1_6_4_b17_b4
            · exact ok_root_1_6_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_1_6_4_b17_b6
            · exact ok_root_1_6_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
            · exact ok_root_1_6_4_b17_b8
            · exact ok_root_1_6_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
            · exact ok_root_1_6_4_b17_b10
            · exact ok_root_1_6_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
            · exact ok_root_1_6_4_b17_b12
            · exact ok_root_1_6_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
            · exact ok_root_1_6_4_b17_b14
            · exact ok_root_1_6_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
            · exact ok_root_1_6_4_b17_b16
            · exact ok_root_1_6_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
            · exact ok_root_1_6_4_b17_b18
            · exact ok_root_1_6_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1254)
            · exact ok_root_1_6_4_b17_b20
            · exact ok_root_1_6_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_1_6_4_b17_b22
            · exact ok_root_1_6_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_1_6_4_b17_b24
            · exact ok_root_1_6_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1356)
            · exact ok_root_1_6_4_b17_b26
            · exact ok_root_1_6_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_1_6_4_b17_b28
            · exact ok_root_1_6_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_1_6_4_b17_b30
            · exact ok_root_1_6_4_b17_b31

theorem ok_root_1_6_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_4.l suffix1489 = some suffix1498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_4.l ([0, 4609690578484042546, 4609506246524238730, 4610393985784069446, 9, 4411637911439546970, 4573697472408328850, 4394230202016734254, 4421713945572711878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1498
  | decide +kernel

theorem ok_root_1_6_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_4.r suffix1498 = some suffix1629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_4.r ([0, 21, 21, 4608492070998701834, 4608236521023984958, 4609998119290428242, 21, 4527994028005370094, 0, 21, 311, 21, 311, 21, 311, 311, 21, 311, 311, 311, 311, 311, 767, 21, 767, 311, 311, 311, 311, 9, 4609691239255828178, 4609497159597988026, 4609101396045272674, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 4608847262545605430, 4610112580411849386, 4609672784997005378, 21, 0, 311, 311, 311, 311, 311, 311, 311, 311, 9, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 4610635552549510066, 311, 311, 311, 311, 0, 311, 311, 311, 767, 311, 311, 311, 311, 311, 311, 767, 767, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 767, 311, 311, 311, 311, 4610562120399337898, 4609832166066410858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1629
  | decide +kernel

theorem ok_root_1_6_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_4.l suffix1629 = some suffix1764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_4.l ([0, 3663486475654029310, 3328282196553920510, 3780905958881771294, 4482218704734380030, 788138417769168590, 1190005553623251962, 2660204268138147470, 2812904305564749814, 9, 2723035095603375438, 970651974564285710, 9, 2221800004875005950, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1119, 311, 311, 311, 311, 311, 311, 311, 1119, 311, 311, 311, 3682284447383985966, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 258811297585360358, 2026786954621239114, 2392370172889873190, 2246172375741156998, 0, 311, 311, 311, 311, 1119, 311, 311, 311, 1, 311, 9, 311, 311, 311, 1119, 311, 311, 311, 1119, 311, 311, 311, 1119, 311, 1119, 311, 1119, 1119, 1119, 311, 2354241440900050166, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 9, 311, 311, 9, 311, 311, 611058912903138358, 115223557263563894, 637843372638247650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1764
  | decide +kernel

theorem ok_root_1_6_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix1765 = some suffix1787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1787
  | decide +kernel

theorem ok_root_1_6_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix1787 = some suffix1794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1794
  | decide +kernel

theorem ok_root_1_6_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix1794 = some suffix1815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1815
  | decide +kernel

theorem ok_root_1_6_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix1815 = some suffix1826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1826
  | decide +kernel

theorem ok_root_1_6_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix1826 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l ([1432152564860885482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_1_6_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix1827 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_1_6_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix1827 = some suffix1828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l ([1224987754433697938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1828
  | decide +kernel

theorem ok_root_1_6_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix1828 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_1_6_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix1829 = some suffix1852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1852
  | decide +kernel

theorem ok_root_1_6_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix1852 = some suffix1870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1870
  | decide +kernel

theorem ok_root_1_6_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix1870 = some suffix1894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1894
  | decide +kernel

theorem ok_root_1_6_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix1894 = some suffix1918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1918
  | decide +kernel

theorem ok_root_1_6_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix1918 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l ([41534726057426462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_1_6_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix1919 = some suffix1920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r ([707073282242533946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1920
  | decide +kernel

theorem ok_root_1_6_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix1920 = some suffix1921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l ([754004894917540618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1921
  | decide +kernel

theorem ok_root_1_6_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix1921 = some suffix1922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r ([608548810527864906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1922
  | decide +kernel

theorem ok_root_1_6_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix1922 = some suffix1955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1955
  | decide +kernel

theorem ok_root_1_6_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix1955 = some suffix1980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1980
  | decide +kernel

theorem ok_root_1_6_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix1980 = some suffix2013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2013
  | decide +kernel

theorem ok_root_1_6_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix2013 = some suffix2044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2044
  | decide +kernel

theorem ok_root_1_6_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix2044 = some suffix2063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1119, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2063
  | decide +kernel

theorem ok_root_1_6_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix2063 = some suffix2064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r ([1360095048879019730] ++ tail) = some tail from by
      intro tail
      rfl) suffix2064
  | decide +kernel

theorem ok_root_1_6_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix2064 = some suffix2075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2075
  | decide +kernel

theorem ok_root_1_6_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix2075 = some suffix2076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r ([1233994843227206826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2076
  | decide +kernel

theorem ok_root_1_6_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix2076 = some suffix2109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2109
  | decide +kernel

theorem ok_root_1_6_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix2109 = some suffix2142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2142
  | decide +kernel

theorem ok_root_1_6_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix2142 = some suffix2175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2175
  | decide +kernel

theorem ok_root_1_6_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix2175 = some suffix2208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2208
  | decide +kernel

theorem ok_root_1_6_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix2208 = some suffix2232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1119, 311, 311, 311, 311, 311, 311, 311, 6864608622442714, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2232
  | decide +kernel

theorem ok_root_1_6_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix2232 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 17, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_1_6_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix2254 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_1_6_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix2277 = some suffix2302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix2302
  | decide +kernel

theorem ok_root_1_6_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_4.r suffix1764 = some suffix2302 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_0.l T3_1.r T4_6.l T5_4.r suffix1765 = some suffix2302
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1787)
            · exact ok_root_1_6_4_b21_b0
            · exact ok_root_1_6_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
            · exact ok_root_1_6_4_b21_b2
            · exact ok_root_1_6_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_1_6_4_b21_b4
            · exact ok_root_1_6_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_1_6_4_b21_b6
            · exact ok_root_1_6_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
            · exact ok_root_1_6_4_b21_b8
            · exact ok_root_1_6_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
            · exact ok_root_1_6_4_b21_b10
            · exact ok_root_1_6_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
            · exact ok_root_1_6_4_b21_b12
            · exact ok_root_1_6_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
            · exact ok_root_1_6_4_b21_b14
            · exact ok_root_1_6_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2076)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
            · exact ok_root_1_6_4_b21_b16
            · exact ok_root_1_6_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2013)
            · exact ok_root_1_6_4_b21_b18
            · exact ok_root_1_6_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
            · exact ok_root_1_6_4_b21_b20
            · exact ok_root_1_6_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
            · exact ok_root_1_6_4_b21_b22
            · exact ok_root_1_6_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_1_6_4_b21_b24
            · exact ok_root_1_6_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_1_6_4_b21_b26
            · exact ok_root_1_6_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
            · exact ok_root_1_6_4_b21_b28
            · exact ok_root_1_6_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_1_6_4_b21_b30
            · exact ok_root_1_6_4_b21_b31

theorem ok_root_1_6_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_4.l suffix2302 = some suffix2308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_4.l ([0, 4032668377608809534, 9, 4114111918296898338, 2516221803141778266, 1070320792361642466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2308
  | decide +kernel

theorem ok_root_1_6_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_4.r suffix2308 = some suffix2431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_4.r ([0, 4607471750217418778, 4607230381444736250, 3689788498281384330, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 3501552184915952922, 9, 915616105274127994, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 3707359083102461958, 1122588174786663818, 1369534089379025606, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 2813327875239757938, 3443190932347380078, 0, 311, 311, 311, 311, 311, 311, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1015442965024879650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2431
  | decide +kernel

theorem ok_root_1_6_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_4.l suffix2431 = some suffix2432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_4.l ([2678719498610221054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2432
  | decide +kernel

theorem ok_root_1_6_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_4.r suffix2432 = some suffix2649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_4.r ([0, 4321854759277075958, 4231351758792637518, 4610428328527445582, 4609926866118868030, 4105796480140206078, 0, 4367057881477528782, 4196149793426980502, 623, 623, 767, 767, 623, 623, 311, 767, 4133055418640031062, 13, 4223290138690141614, 767, 3872167696972660542, 4006699542443359622, 3944506765584531446, 4115005835523702254, 4178272360262909846, 0, 767, 767, 767, 767, 4322545251685842734, 767, 9, 767, 767, 767, 767, 767, 311, 311, 311, 311, 767, 767, 767, 767, 3872634095331352574, 767, 767, 767, 13, 4331099452733275478, 3880519587511701174, 9, 4331517265872760798, 4376056284597075430, 4294525299003726878, 4610560356010573286, 4610041309993352122, 0, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 3953857132566536190, 623, 3183715688742027262, 623, 9, 623, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 0, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 0, 4350173779649937382, 311, 9, 311, 311, 311, 311, 311, 9, 4242017019874221998, 9, 9, 9, 3318832568061484990, 9, 4296077910793527158, 311, 4260110858081804102, 311, 311, 311, 311, 311, 3899946050097807358, 623, 9, 4314329777684094974, 9, 623, 9, 311, 0, 311, 623, 311, 767, 311, 311, 311, 311, 767, 767, 767, 767, 767, 623, 311, 767, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 767, 767, 311, 623, 311, 311, 4106139373614554774, 4015609984909769942, 4493963512250654654, 4376267390511111486, 3520948910393683966, 0, 623, 4115502814431043206, 767, 623, 623, 3548392617476399102, 623, 623, 623, 623, 623, 623, 623, 623, 623, 13, 3282777245408436222, 623, 3363429111871712934, 4232719574833659902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2649
  | decide +kernel

theorem ok_root_1_6_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_4.l suffix2649 = some suffix2650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_4.l ([3502316152222436354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2650
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
