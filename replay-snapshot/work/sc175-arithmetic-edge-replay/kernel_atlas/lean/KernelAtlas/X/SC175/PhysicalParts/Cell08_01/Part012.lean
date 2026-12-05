import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_9_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_9.l T5_9.l suffix13150 = some suffix13151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_9.l T5_9.l ([2173437082346635270] ++ tail) = some tail from by
      intro tail
      rfl) suffix13151
  | decide +kernel

theorem ok_root_3_9_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_9.l T5_9.r suffix13151 = some suffix13151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13151
  | decide +kernel

theorem ok_root_3_9_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_9.r T5_9.l suffix13151 = some suffix13280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.l T4_9.r T5_9.l ([0, 2299502953480757254, 2361514757555487086, 0, 299, 299, 299, 299, 299, 299, 299, 3387584351534088702, 2909886449512292598, 1, 1, 3362176638025670662, 1, 1088438475465682990, 1280905173475718218, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 0, 299, 299, 299, 299, 299, 299, 299, 1370163604727502962, 299, 299, 299, 327, 299, 299, 299, 299, 299, 299, 299, 9, 299, 299, 299, 327, 299, 299, 299, 327, 299, 299, 1731715690004770822, 1784179446831534990, 2102122559682473990, 2065789297603899398, 0, 299, 299, 299, 299, 299, 299, 327, 299, 299, 327, 299, 0, 327, 327, 299, 299, 327, 327, 299, 327, 327, 1, 327, 327, 327, 327, 327, 299, 299, 327, 327, 299, 299, 327, 327, 327, 327, 327, 327, 327, 327, 1, 2497406138710052870] ++ tail) = some tail from by
      intro tail
      rfl) suffix13280
  | decide +kernel

theorem ok_root_3_9_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_9.r T5_9.r suffix13280 = some suffix13294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.l T4_9.r T5_9.r ([0, 3125724310075541210, 3869965623335370910, 3527098134987449626, 3360711917892624390, 9, 2342317250174044330, 9, 2080774649748785122, 2182020416027464598, 2973977089669915446, 2901308192936388330, 2622257222753858070, 2630670604124800538] ++ tail) = some tail from by
      intro tail
      rfl) suffix13294
  | decide +kernel

theorem ok_root_3_9_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_9.l T5_9.l suffix13294 = some suffix13294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13294
  | decide +kernel

theorem ok_root_3_9_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_9.l T5_9.r suffix13294 = some suffix13294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13294
  | decide +kernel

theorem ok_root_3_9_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_9.r T5_9.l suffix13294 = some suffix13295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.l T2_1.r T3_3.r T4_9.r T5_9.l ([2361771200422461446] ++ tail) = some tail from by
      intro tail
      rfl) suffix13295
  | decide +kernel

theorem ok_root_3_9_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_9.r T5_9.r suffix13295 = some suffix13296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.l T2_1.r T3_3.r T4_9.r T5_9.r ([2945466302190473438] ++ tail) = some tail from by
      intro tail
      rfl) suffix13296
  | decide +kernel

theorem ok_root_3_9_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_9.l T5_9.l suffix13296 = some suffix13296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13296
  | decide +kernel

theorem ok_root_3_9_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_9.l T5_9.r suffix13296 = some suffix13296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13296
  | decide +kernel

theorem ok_root_3_9_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_9.r T5_9.l suffix13296 = some suffix13332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.l T4_9.r T5_9.l ([0, 5547984484756566, 364797707105799806, 6695084266993858, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 347187379338058910, 6053845590866058, 67656820221926370, 6730508674685554, 5850371850632382, 21, 5710128166058994] ++ tail) = some tail from by
      intro tail
      rfl) suffix13332
  | decide +kernel

theorem ok_root_3_9_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_9.r T5_9.r suffix13332 = some suffix13333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.l T4_9.r T5_9.r ([1022322900649061370] ++ tail) = some tail from by
      intro tail
      rfl) suffix13333
  | decide +kernel

theorem ok_root_3_9_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_9.l T5_9.l suffix13333 = some suffix13333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13333
  | decide +kernel

theorem ok_root_3_9_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_9.l T5_9.r suffix13333 = some suffix13333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13333
  | decide +kernel

theorem ok_root_3_9_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_9.r T5_9.l suffix13333 = some suffix13334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_3.r T4_9.r T5_9.l ([5627965231839330] ++ tail) = some tail from by
      intro tail
      rfl) suffix13334
  | decide +kernel

theorem ok_root_3_9_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_9.r T5_9.r suffix13334 = some suffix13334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_3.r T4_9.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13334
  | decide +kernel

theorem ok_root_3_9_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_9.l T5_9.l suffix13334 = some suffix13334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13334
  | decide +kernel

theorem ok_root_3_9_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_9.l T5_9.r suffix13334 = some suffix13334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13334
  | decide +kernel

theorem ok_root_3_9_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_9.r T5_9.l suffix13334 = some suffix13478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.l T4_9.r T5_9.l ([0, 430921463554372842, 466122664134571898, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 241823149648246602, 79147887962880290, 299, 299, 665684830222022042, 327, 299, 299, 327, 327, 299, 299, 0, 299, 176542113850866990, 299, 299, 299, 9, 299, 299, 299, 429715540475296306, 299, 299, 299, 327, 299, 299, 6526880630905674, 5884594511215870, 299, 299, 6447930525252362, 299, 299, 385515421412882658, 535, 299, 299, 327, 186670805654960770, 299, 299, 64803892050784278, 843384766361621370, 1264795410916962686, 1300256087491998662, 0, 327, 327, 299, 299, 327, 327, 299, 299, 327, 327, 327, 327, 327, 327, 327, 327, 327, 299, 299, 327, 327, 299, 327, 327, 327, 327, 327, 327, 0, 327, 327, 299, 299, 327, 327, 299, 299, 327, 327, 327, 327, 327, 327, 327, 327, 327, 535, 299, 327, 327, 327, 299, 327, 327, 535, 327, 327, 327, 327, 327, 327, 1615742990863233030, 1479899691742130486, 7592040200132538, 24690804173830754, 7302306043205330, 6369298255632722, 900030340502910034, 944436557928986250, 818693388126647094, 827018199429018978] ++ tail) = some tail from by
      intro tail
      rfl) suffix13478
  | decide +kernel

theorem ok_root_3_9_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_9.r T5_9.r suffix13478 = some suffix13493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.l T4_9.r T5_9.r ([0, 1441922037113146002, 1846903024667749242, 1225389182121318858, 1650780377464665754, 1974599746277668490, 2208171200590309554, 1631772304700421322, 1982424266652710906, 726407758357167098, 275524806327933906, 1434493245948606634, 1767267037382531522, 934215455772465114, 1424456904506546602] ++ tail) = some tail from by
      intro tail
      rfl) suffix13493
  | decide +kernel

theorem ok_root_3_9_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_9.l T5_9.l suffix13493 = some suffix13493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13493
  | decide +kernel

theorem ok_root_3_9_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_9.l T5_9.r suffix13493 = some suffix13493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13493
  | decide +kernel

theorem ok_root_3_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_9.r T5_9.l suffix13493 = some suffix13494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_3.r T4_9.r T5_9.l ([799057211362856966] ++ tail) = some tail from by
      intro tail
      rfl) suffix13494
  | decide +kernel

theorem ok_root_3_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_9.r T5_9.r suffix13494 = some suffix13495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_3.r T4_9.r T5_9.r ([1738668083578107010] ++ tail) = some tail from by
      intro tail
      rfl) suffix13495
  | decide +kernel

theorem ok_root_3_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_9.v).add T5_9.v) T1_8 T2_1 T3_3 T4_9 T5_9 suffix13102 = some suffix13495 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_3 T4_9 T5_9 suffix13103 = some suffix13495
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13103)
            · exact ok_root_3_9_9_b0
            · exact ok_root_3_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13148)
            · exact ok_root_3_9_9_b2
            · exact ok_root_3_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
            · exact ok_root_3_9_9_b4
            · exact ok_root_3_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
            · exact ok_root_3_9_9_b6
            · exact ok_root_3_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13151)
            · exact ok_root_3_9_9_b8
            · exact ok_root_3_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13280)
            · exact ok_root_3_9_9_b10
            · exact ok_root_3_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13294)
            · exact ok_root_3_9_9_b12
            · exact ok_root_3_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13295)
            · exact ok_root_3_9_9_b14
            · exact ok_root_3_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
            · exact ok_root_3_9_9_b16
            · exact ok_root_3_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13332)
            · exact ok_root_3_9_9_b18
            · exact ok_root_3_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13333)
            · exact ok_root_3_9_9_b20
            · exact ok_root_3_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
            · exact ok_root_3_9_9_b22
            · exact ok_root_3_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13334)
            · exact ok_root_3_9_9_b24
            · exact ok_root_3_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13478)
            · exact ok_root_3_9_9_b26
            · exact ok_root_3_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13493)
            · exact ok_root_3_9_9_b28
            · exact ok_root_3_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13494)
            · exact ok_root_3_9_9_b30
            · exact ok_root_3_9_9_b31

theorem ok_root_3_9_10 : run_root_3_9 T5_10 suffix13495 = some suffix13498 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_10 ([0, 3670816893287294658, 2964331735181617434] ++ tail) = some tail from by
      intro tail
      rfl) suffix13498
  | decide +kernel

theorem ok_root_3_9_11 : run_root_3_9 T5_11 suffix13498 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_11 ([4238947186531707018] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix13023 = some suffix13499 := by
  have h12 : allH [] run_root_3_9 suffix13499 = some suffix13499 := rfl
  have h11 := prepend (f := run_root_3_9) ok_root_3_9_11 h12
  have h10 := prepend (f := run_root_3_9) ok_root_3_9_10 h11
  have h9 := prepend (f := run_root_3_9) ok_root_3_9_9 h10
  have h8 := prepend (f := run_root_3_9) ok_root_3_9_8 h9
  have h7 := prepend (f := run_root_3_9) ok_root_3_9_7 h8
  have h6 := prepend (f := run_root_3_9) ok_root_3_9_6 h7
  have h5 := prepend (f := run_root_3_9) ok_root_3_9_5 h6
  have h4 := prepend (f := run_root_3_9) ok_root_3_9_4 h5
  have h3 := prepend (f := run_root_3_9) ok_root_3_9_3 h4
  have h2 := prepend (f := run_root_3_9) ok_root_3_9_2 h3
  have h1 := prepend (f := run_root_3_9) ok_root_3_9_1 h2
  have h0 := prepend (f := run_root_3_9) ok_root_3_9_0 h1
  exact h0

noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_10.v).add v.v) T1_8 T2_1 T3_3 T4_10 v

theorem ok_root_3_10_0 : run_root_3_10 T5_0 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix13499 = some suffix13499 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13499
  | decide +kernel

theorem ok_root_3_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_8.l suffix13500 = some suffix13500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13500
  | decide +kernel

theorem ok_root_3_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_8.r suffix13500 = some suffix13538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_8.r ([0, 3627416401528606910, 0, 299, 299, 299, 299, 2559091321411606898, 1940127614557782022, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 0, 299, 299, 299, 299, 299, 299, 1632312970394894582] ++ tail) = some tail from by
      intro tail
      rfl) suffix13538
  | decide +kernel

theorem ok_root_3_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_8.l suffix13538 = some suffix13538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13538
  | decide +kernel

theorem ok_root_3_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_8.r suffix13538 = some suffix13539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13539
  | decide +kernel

theorem ok_root_3_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_8.l suffix13539 = some suffix13539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13539
  | decide +kernel

theorem ok_root_3_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_8.r suffix13539 = some suffix13539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13539
  | decide +kernel

theorem ok_root_3_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_8.l suffix13539 = some suffix13539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13539
  | decide +kernel

theorem ok_root_3_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_8.r suffix13539 = some suffix13539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13539
  | decide +kernel

theorem ok_root_3_10_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_8.l suffix13539 = some suffix13539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13539
  | decide +kernel

theorem ok_root_3_10_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_8.r suffix13539 = some suffix13578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.l T4_10.l T5_8.r ([0, 3461670675307536390, 2579717127634550790, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 2497988204211666950, 3335535430901202950, 2975892732421382150, 3592904155931975686] ++ tail) = some tail from by
      intro tail
      rfl) suffix13578
  | decide +kernel

theorem ok_root_3_10_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_8.l suffix13578 = some suffix13578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13578
  | decide +kernel

theorem ok_root_3_10_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_8.r suffix13578 = some suffix13579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.l T4_10.r T5_8.r ([3619359178823094846] ++ tail) = some tail from by
      intro tail
      rfl) suffix13579
  | decide +kernel

theorem ok_root_3_10_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_8.l suffix13579 = some suffix13579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13579
  | decide +kernel

theorem ok_root_3_10_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_8.r suffix13579 = some suffix13579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.r T4_10.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13579
  | decide +kernel

theorem ok_root_3_10_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_8.l suffix13579 = some suffix13579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13579
  | decide +kernel

theorem ok_root_3_10_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_8.r suffix13579 = some suffix13579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_3.r T4_10.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13579
  | decide +kernel

theorem ok_root_3_10_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_8.l suffix13579 = some suffix13580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_8.l ([7770717889177346] ++ tail) = some tail from by
      intro tail
      rfl) suffix13580
  | decide +kernel

theorem ok_root_3_10_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_8.r suffix13580 = some suffix13722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.l T4_10.l T5_8.r ([0, 7330535855556562, 0, 1215979212835811046, 299, 299, 299, 299, 299, 21, 21, 6354729024071878, 21, 610752317584697394, 0, 2614053707864389442, 299, 3423597336817834450, 21, 7331488545155306, 551, 2155012000903727074, 2504467583751871598, 4617646613811014, 2378463551116778418, 8725248123417158, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 551, 299, 299, 8345904163411210, 299, 299, 299, 299, 299, 395927455396787166, 299, 551, 299, 1435847832562361350, 0, 299, 299, 299, 299, 299, 299, 551, 299, 299, 551, 299, 551, 551, 855279244504154862, 551, 551, 551, 299, 551, 299, 551, 299, 551, 6961280681710874, 0, 492831895036921850, 1417789453722468830, 21, 21, 6485926392491062, 6336444434828130, 8082004305770218, 0, 551, 551, 551, 21, 551, 551, 551, 551, 21, 551, 551, 551, 551, 551, 551, 551, 89543552663877322, 0, 551, 551, 551, 551, 21, 551, 756129151381992706, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 21, 7461527753267682, 551, 551, 551, 551, 551, 551, 551, 551, 7162667327707186, 7102017339349162] ++ tail) = some tail from by
      intro tail
      rfl) suffix13722
  | decide +kernel

theorem ok_root_3_10_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_8.l suffix13722 = some suffix13722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13722
  | decide +kernel

theorem ok_root_3_10_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_8.r suffix13722 = some suffix13735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.l T4_10.r T5_8.r ([0, 2091002832525900626, 0, 551, 551, 551, 551, 348426435492081158, 1586942721163127998, 1318533798574835578, 1097088300002241114, 2101153522460658226, 970670851381086522] ++ tail) = some tail from by
      intro tail
      rfl) suffix13735
  | decide +kernel

theorem ok_root_3_10_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_8.l suffix13735 = some suffix13735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13735
  | decide +kernel

theorem ok_root_3_10_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_8.r suffix13735 = some suffix13736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.r T4_10.l T5_8.r ([6266518324344706] ++ tail) = some tail from by
      intro tail
      rfl) suffix13736
  | decide +kernel

theorem ok_root_3_10_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_8.l suffix13736 = some suffix13736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13736
  | decide +kernel

theorem ok_root_3_10_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_8.r suffix13736 = some suffix13736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_3.r T4_10.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13736
  | decide +kernel

theorem ok_root_3_10_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_8.l suffix13736 = some suffix13736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13736
  | decide +kernel

theorem ok_root_3_10_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_8.r suffix13736 = some suffix13884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.l T4_10.l T5_8.r ([0, 1526613685969367046, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 1026818551224046038, 299, 551, 299, 551, 299, 551, 299, 1607782980363268382, 299, 551, 299, 2291953493007073646, 0, 299, 299, 551, 299, 299, 299, 299, 299, 299, 551, 299, 299, 299, 299, 551, 299, 551, 299, 551, 299, 551, 299, 551, 299, 551, 299, 551, 299, 551, 299, 1228549235745976326, 0, 299, 299, 299, 551, 299, 551, 2327937137983340550, 3012564291491766278, 2210439022246907910, 2768903581815283718, 441351243416064846, 0, 551, 551, 551, 299, 594226310109197310, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 21, 551, 551, 551, 551, 551, 585016371495040322, 551, 1346188173871477858, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 125298654121554942, 539894830977463118, 1319552569701036542, 2012861342677996286, 1143833371734962198, 1841795247705018558] ++ tail) = some tail from by
      intro tail
      rfl) suffix13884
  | decide +kernel

theorem ok_root_3_10_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_8.l suffix13884 = some suffix13884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13884
  | decide +kernel

theorem ok_root_3_10_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_8.r suffix13884 = some suffix13894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.l T4_10.r T5_8.r ([0, 3137641143774315706, 2993323645802619774, 3408415243575534206, 2030032067875694266, 2561153539084183442, 1858803206527051106, 2543741088831898834, 9, 2480708500983366470] ++ tail) = some tail from by
      intro tail
      rfl) suffix13894
  | decide +kernel

theorem ok_root_3_10_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_8.l suffix13894 = some suffix13894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13894
  | decide +kernel

theorem ok_root_3_10_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_8.r suffix13894 = some suffix13895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.r T4_10.l T5_8.r ([1218702370687012870] ++ tail) = some tail from by
      intro tail
      rfl) suffix13895
  | decide +kernel

theorem ok_root_3_10_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_8.l suffix13895 = some suffix13895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13895
  | decide +kernel

theorem ok_root_3_10_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_8.r suffix13895 = some suffix13896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_3.r T4_10.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13896
  | decide +kernel

theorem ok_root_3_10_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_3.v).add T4_10.v).add T5_8.v) T1_8 T2_1 T3_3 T4_10 T5_8 suffix13499 = some suffix13896 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_3 T4_10 T5_8 suffix13500 = some suffix13896
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13500)
            · exact ok_root_3_10_8_b0
            · exact ok_root_3_10_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
            · exact ok_root_3_10_8_b2
            · exact ok_root_3_10_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_8_b4
            · exact ok_root_3_10_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_8_b6
            · exact ok_root_3_10_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_8_b8
            · exact ok_root_3_10_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13578)
            · exact ok_root_3_10_8_b10
            · exact ok_root_3_10_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
            · exact ok_root_3_10_8_b12
            · exact ok_root_3_10_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
            · exact ok_root_3_10_8_b14
            · exact ok_root_3_10_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13580)
            · exact ok_root_3_10_8_b16
            · exact ok_root_3_10_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13722)
            · exact ok_root_3_10_8_b18
            · exact ok_root_3_10_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13735)
            · exact ok_root_3_10_8_b20
            · exact ok_root_3_10_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
            · exact ok_root_3_10_8_b22
            · exact ok_root_3_10_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13736)
            · exact ok_root_3_10_8_b24
            · exact ok_root_3_10_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13884)
            · exact ok_root_3_10_8_b26
            · exact ok_root_3_10_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13894)
            · exact ok_root_3_10_8_b28
            · exact ok_root_3_10_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13895)
            · exact ok_root_3_10_8_b30
            · exact ok_root_3_10_8_b31

theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_9.l suffix13897 = some suffix13992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_9.l ([0, 3877862886353147218, 3287635204843936074, 3779557423417661298, 3706681484019505610, 685171631602173686, 2170742084780575822, 2756211191276928014, 2720181651388537926, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 3179549058239200034, 1257436681101861758, 2242799790563502594, 3152590106494793730, 2882311392567753322] ++ tail) = some tail from by
      intro tail
      rfl) suffix13992
  | decide +kernel

theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_9.r suffix13992 = some suffix13996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_10.l T5_9.r ([0, 2540036936565173114, 2963375756535511954, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix13996
  | decide +kernel

theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_9.l suffix13996 = some suffix13999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_9.l ([0, 3509420756230478114, 3490675947571518178] ++ tail) = some tail from by
      intro tail
      rfl) suffix13999
  | decide +kernel

theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_9.r suffix13999 = some suffix14000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.l T4_10.r T5_9.r ([3080469578410683106] ++ tail) = some tail from by
      intro tail
      rfl) suffix14000
  | decide +kernel

theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_9.l suffix14000 = some suffix14001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_9.l ([2098685182006961866] ++ tail) = some tail from by
      intro tail
      rfl) suffix14001
  | decide +kernel

theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_9.r suffix14001 = some suffix14001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_1.l T3_3.r T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14001
  | decide +kernel

theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_9.l suffix14001 = some suffix14001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_1.l T3_3.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14001
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
