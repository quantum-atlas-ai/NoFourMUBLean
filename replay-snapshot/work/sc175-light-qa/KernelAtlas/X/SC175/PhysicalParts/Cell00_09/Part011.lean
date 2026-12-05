import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_09.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_1.v).add v.v) T1_0 T2_9 T3_3 T4_1 v

theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix12009 = some suffix12009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12009
  | decide +kernel

theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix12009 = some suffix12009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12009
  | decide +kernel

theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix12009 = some suffix12009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12009
  | decide +kernel

theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix12009 = some suffix12009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12009
  | decide +kernel

theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix12009 = some suffix12088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_4 ([0, 0, 4611063535945999982, 4354741177262544302, 1651646704065190818, 3397221716987862726, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 0, 9, 1776902646957174134, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 9, 9, 0, 5, 2613675037642726870, 0, 831, 115, 115, 831, 115, 115, 15, 115, 15, 5, 5, 15, 831, 2461379638237075666, 5, 0, 1281463206585744886, 2604100669657702398, 0, 115, 115, 115, 115, 115, 115, 115, 115, 831, 115, 15, 831, 1123124736391085750, 115, 115, 115, 2388715395894475830, 2046045544200695550, 1569086653069311438, 1577627658526523222] ++ tail) = some tail from by
      intro tail
      rfl) suffix12088
  | decide +kernel

theorem ok_root_3_1_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_1.l T5_5.l suffix12089 = some suffix12089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12089
  | decide +kernel

theorem ok_root_3_1_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_1.l T5_5.r suffix12089 = some suffix12089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12089
  | decide +kernel

theorem ok_root_3_1_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_1.r T5_5.l suffix12089 = some suffix12141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.l T4_1.r T5_5.l ([0, 1787927730195154034, 0, 115, 115, 115, 115, 115, 2463035275604361222, 0, 831, 831, 918734063903323682, 17, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 831, 115, 115, 831, 831, 115, 115, 115, 115, 831, 831, 115, 115, 0, 831, 831, 115, 831, 831, 831, 831, 115, 831, 831, 831, 3985684090266882970, 2237539812000776198] ++ tail) = some tail from by
      intro tail
      rfl) suffix12141
  | decide +kernel

theorem ok_root_3_1_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_1.r T5_5.r suffix12141 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.l T4_1.r T5_5.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_1_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_1.l T5_5.l suffix12143 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_1_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_1.l T5_5.r suffix12143 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_1_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_1.r T5_5.l suffix12143 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.l T3_3.r T4_1.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_1_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_1.r T5_5.r suffix12143 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.l T3_3.r T4_1.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_1_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_1.l T5_5.l suffix12143 = some suffix12144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_1.l T5_5.l ([1489925048341875170] ++ tail) = some tail from by
      intro tail
      rfl) suffix12144
  | decide +kernel

theorem ok_root_3_1_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_1.l T5_5.r suffix12144 = some suffix12144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12144
  | decide +kernel

theorem ok_root_3_1_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_1.r T5_5.l suffix12144 = some suffix12295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.l T4_1.r T5_5.l ([0, 1804706328202201530, 1026819555833832834, 0, 115, 115, 115, 115, 115, 115, 115, 0, 9, 831, 115, 831, 831, 831, 17, 115, 831, 831, 831, 2580121210502250502, 9, 9, 2056713680324802730, 9, 737719521532570506, 144114841468331730, 0, 115, 115, 115, 115, 831, 115, 115, 115, 115, 115, 115, 831, 115, 115, 115, 115, 115, 115, 115, 831, 115, 115, 115, 115, 115, 115, 115, 831, 115, 115, 0, 831, 115, 831, 831, 831, 831, 831, 831, 115, 831, 831, 831, 115, 831, 831, 831, 115, 831, 831, 831, 115, 831, 831, 831, 115, 831, 831, 831, 115, 831, 0, 831, 831, 831, 115, 831, 0, 831, 831, 831, 831, 831, 831, 1326683224140647606, 179237768476470154, 0, 115, 115, 115, 115, 115, 115, 831, 115, 115, 831, 115, 0, 831, 831, 115, 831, 831, 831, 831, 831, 9, 9, 831, 1533461156137217214, 831, 831, 831, 115, 831, 831, 831, 115, 831, 831, 250235648665472462, 115, 831, 831, 831, 831, 831, 9, 1768502154783893370] ++ tail) = some tail from by
      intro tail
      rfl) suffix12295
  | decide +kernel

theorem ok_root_3_1_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_1.r T5_5.r suffix12295 = some suffix12309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.l T4_1.r T5_5.r ([0, 1859948903855521798, 1256502191569228834, 1116890441207542334, 1877674317869142430, 17, 1143912469524340974, 17, 1733409452433981446, 8478734686390330, 243193186723095866, 369293539230245678, 909726699970380222, 927740438258507822] ++ tail) = some tail from by
      intro tail
      rfl) suffix12309
  | decide +kernel

theorem ok_root_3_1_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_1.l T5_5.l suffix12309 = some suffix12309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12309
  | decide +kernel

theorem ok_root_3_1_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_1.l T5_5.r suffix12309 = some suffix12309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12309
  | decide +kernel

theorem ok_root_3_1_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_1.r T5_5.l suffix12309 = some suffix12310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_3.r T4_1.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12310
  | decide +kernel

theorem ok_root_3_1_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_1.r T5_5.r suffix12310 = some suffix12311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_3.r T4_1.r T5_5.r ([2192381334422028294] ++ tail) = some tail from by
      intro tail
      rfl) suffix12311
  | decide +kernel

theorem ok_root_3_1_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_1.l T5_5.l suffix12311 = some suffix12311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12311
  | decide +kernel

theorem ok_root_3_1_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_1.l T5_5.r suffix12311 = some suffix12311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12311
  | decide +kernel

theorem ok_root_3_1_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_1.r T5_5.l suffix12311 = some suffix12361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.l T4_1.r T5_5.l ([0, 1949204192836981630, 1724507747821064198, 998839868945602610, 0, 831, 831, 15, 831, 831, 831, 115, 831, 15, 15, 831, 831, 115, 831, 15, 15, 831, 831, 831, 831, 15, 15, 831, 831, 0, 831, 831, 831, 831, 831, 831, 831, 831, 831, 831, 15, 831, 831, 831, 3350404517286909074, 1688374114299523078, 1399110265605199906, 837000391215289506, 5, 1327769785592713990] ++ tail) = some tail from by
      intro tail
      rfl) suffix12361
  | decide +kernel

theorem ok_root_3_1_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_1.r T5_5.r suffix12361 = some suffix12363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.l T4_1.r T5_5.r ([0, 1175270885864710150] ++ tail) = some tail from by
      intro tail
      rfl) suffix12363
  | decide +kernel

theorem ok_root_3_1_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_1.l T5_5.l suffix12363 = some suffix12363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12363
  | decide +kernel

theorem ok_root_3_1_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_1.l T5_5.r suffix12363 = some suffix12363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12363
  | decide +kernel

theorem ok_root_3_1_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_1.r T5_5.l suffix12363 = some suffix12364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_3.r T4_1.r T5_5.l ([2975748727651701030] ++ tail) = some tail from by
      intro tail
      rfl) suffix12364
  | decide +kernel

theorem ok_root_3_1_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_1.r T5_5.r suffix12364 = some suffix12364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_3.r T4_1.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12364
  | decide +kernel

theorem ok_root_3_1_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_1.l T5_5.l suffix12364 = some suffix12364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12364
  | decide +kernel

theorem ok_root_3_1_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_1.l T5_5.r suffix12364 = some suffix12364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12364
  | decide +kernel

theorem ok_root_3_1_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_1.r T5_5.l suffix12364 = some suffix12530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.l T4_1.r T5_5.l ([0, 566173718687423370, 8452854252157010, 0, 115, 115, 15, 15, 831, 831, 115, 115, 115, 115, 115, 115, 831, 831, 115, 115, 831, 831, 15, 15, 831, 831, 115, 831, 831, 831, 15, 15, 831, 831, 115, 115, 0, 831, 831, 115, 831, 831, 831, 831, 831, 831, 831, 115, 831, 831, 831, 115, 831, 831, 831, 15, 831, 831, 831, 831, 831, 831, 15, 831, 831, 831, 831, 831, 0, 831, 831, 831, 831, 831, 831, 831, 831, 831, 0, 831, 831, 831, 831, 831, 831, 831, 831, 831, 831, 831, 831, 831, 610646764031249894, 7823958390098810, 0, 115, 115, 115, 115, 831, 831, 115, 115, 9, 831, 115, 115, 831, 115, 115, 831, 831, 115, 115, 831, 115, 115, 762951115172064998, 115, 115, 831, 831, 831, 0, 831, 831, 115, 831, 831, 831, 115, 831, 831, 831, 115, 831, 831, 831, 831, 831, 831, 831, 115, 831, 831, 831, 831, 831, 831, 115242010105789526, 831, 831, 831, 831, 831, 831, 2601536651256740090, 1818996848339412598, 862874733140532042, 53225157443024834, 1443759920083294586, 854654784664507874, 853304582976929182, 16497069955873602, 1398222545547615234, 763980258688858474] ++ tail) = some tail from by
      intro tail
      rfl) suffix12530
  | decide +kernel

theorem ok_root_3_1_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_1.r T5_5.r suffix12530 = some suffix12545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.l T4_1.r T5_5.r ([0, 351279738768433742, 477380146284405030, 981634496465297414, 8091741682403554, 8381935417878282, 8636623228994786, 269864131054265354, 189150623891923326, 8628382049473706, 225109611622355334, 7959852329748538, 8214578544019058, 80273142791087682, 8575716548830206] ++ tail) = some tail from by
      intro tail
      rfl) suffix12545
  | decide +kernel

theorem ok_root_3_1_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_1.l T5_5.l suffix12545 = some suffix12545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12545
  | decide +kernel

theorem ok_root_3_1_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_1.l T5_5.r suffix12545 = some suffix12545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12545
  | decide +kernel

theorem ok_root_3_1_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_1.r T5_5.l suffix12545 = some suffix12549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_3.r T4_1.r T5_5.l ([0, 1796030251492405646, 1669265355582359186, 1326851047197525970] ++ tail) = some tail from by
      intro tail
      rfl) suffix12549
  | decide +kernel

theorem ok_root_3_1_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_1.r T5_5.r suffix12549 = some suffix12552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_3.r T4_1.r T5_5.r ([0, 1161233809612210766, 818696355778266242] ++ tail) = some tail from by
      intro tail
      rfl) suffix12552
  | decide +kernel

theorem ok_root_3_1_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_1.v).add T5_5.v) T1_0 T2_9 T3_3 T4_1 T5_5 suffix12088 = some suffix12552 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_3 T4_1 T5_5 suffix12089 = some suffix12552
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
            · exact ok_root_3_1_5_b0
            · exact ok_root_3_1_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12141)
            · exact ok_root_3_1_5_b2
            · exact ok_root_3_1_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_3_1_5_b4
            · exact ok_root_3_1_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_3_1_5_b6
            · exact ok_root_3_1_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12309)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
            · exact ok_root_3_1_5_b8
            · exact ok_root_3_1_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
            · exact ok_root_3_1_5_b10
            · exact ok_root_3_1_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12309)
            · exact ok_root_3_1_5_b12
            · exact ok_root_3_1_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12310)
            · exact ok_root_3_1_5_b14
            · exact ok_root_3_1_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12311)
            · exact ok_root_3_1_5_b16
            · exact ok_root_3_1_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12361)
            · exact ok_root_3_1_5_b18
            · exact ok_root_3_1_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
            · exact ok_root_3_1_5_b20
            · exact ok_root_3_1_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
            · exact ok_root_3_1_5_b22
            · exact ok_root_3_1_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
            · exact ok_root_3_1_5_b24
            · exact ok_root_3_1_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12530)
            · exact ok_root_3_1_5_b26
            · exact ok_root_3_1_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12545)
            · exact ok_root_3_1_5_b28
            · exact ok_root_3_1_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12549)
            · exact ok_root_3_1_5_b30
            · exact ok_root_3_1_5_b31

theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix12552 = some suffix12555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_6 ([0, 504401467880599622, 8566142908686934] ++ tail) = some tail from by
      intro tail
      rfl) suffix12555
  | decide +kernel

theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix12555 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_7 ([8353911253169078] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_1_8 : run_root_3_1 T5_8 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_1_9 : run_root_3_1 T5_9 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix12009 = some suffix12556 := by
  have h12 : allH [] run_root_3_1 suffix12556 = some suffix12556 := rfl
  have h11 := prepend (f := run_root_3_1) ok_root_3_1_11 h12
  have h10 := prepend (f := run_root_3_1) ok_root_3_1_10 h11
  have h9 := prepend (f := run_root_3_1) ok_root_3_1_9 h10
  have h8 := prepend (f := run_root_3_1) ok_root_3_1_8 h9
  have h7 := prepend (f := run_root_3_1) ok_root_3_1_7 h8
  have h6 := prepend (f := run_root_3_1) ok_root_3_1_6 h7
  have h5 := prepend (f := run_root_3_1) ok_root_3_1_5 h6
  have h4 := prepend (f := run_root_3_1) ok_root_3_1_4 h5
  have h3 := prepend (f := run_root_3_1) ok_root_3_1_3 h4
  have h2 := prepend (f := run_root_3_1) ok_root_3_1_2 h3
  have h1 := prepend (f := run_root_3_1) ok_root_3_1_1 h2
  have h0 := prepend (f := run_root_3_1) ok_root_3_1_0 h1
  exact h0

noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_2.v).add v.v) T1_0 T2_9 T3_3 T4_2 v

theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix12556 = some suffix12556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12556
  | decide +kernel

theorem ok_root_3_2_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_4.l suffix12557 = some suffix12557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12557
  | decide +kernel

theorem ok_root_3_2_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_4.r suffix12557 = some suffix12595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.l T4_2.l T5_4.r ([0, 4609557566273812306, 0, 4609593951065437634, 115, 4609932947457124070, 4610372567596549522, 4609539787427472366, 4607875068240662070, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 115, 115, 115, 15, 115, 15, 115, 115, 0, 115, 115, 115, 15, 115, 115, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12595
  | decide +kernel

theorem ok_root_3_2_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_4.l suffix12595 = some suffix12595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12595
  | decide +kernel

theorem ok_root_3_2_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_4.r suffix12595 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.l T4_2.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_3_2_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_4.l suffix12596 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_3_2_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_4.r suffix12596 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.r T4_2.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_3_2_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_4.l suffix12596 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_3_2_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_4.r suffix12596 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_3.r T4_2.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_3_2_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_4.l suffix12596 = some suffix12596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12596
  | decide +kernel

theorem ok_root_3_2_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_4.r suffix12596 = some suffix12635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.l T4_2.l T5_4.r ([0, 3699268689400699546, 3590237843624447406, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 115, 115, 115, 115, 115, 115, 115, 115, 0, 115, 115, 115, 15, 115, 115, 115, 115, 115, 115, 4609599523618457430, 4608032985641621858, 3081740104057466030, 3851305120020298918] ++ tail) = some tail from by
      intro tail
      rfl) suffix12635
  | decide +kernel

theorem ok_root_3_2_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_4.l suffix12635 = some suffix12635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12635
  | decide +kernel

theorem ok_root_3_2_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_4.r suffix12635 = some suffix12636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.l T4_2.r T5_4.r ([4608014496436517514] ++ tail) = some tail from by
      intro tail
      rfl) suffix12636
  | decide +kernel

theorem ok_root_3_2_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_4.l suffix12636 = some suffix12636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12636
  | decide +kernel

theorem ok_root_3_2_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_4.r suffix12636 = some suffix12636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.r T4_2.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12636
  | decide +kernel

theorem ok_root_3_2_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_4.l suffix12636 = some suffix12636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12636
  | decide +kernel

theorem ok_root_3_2_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_4.r suffix12636 = some suffix12636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.l T2_9.r T3_3.r T4_2.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12636
  | decide +kernel

theorem ok_root_3_2_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_4.l suffix12636 = some suffix12637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_4.l ([3896562343584209922] ++ tail) = some tail from by
      intro tail
      rfl) suffix12637
  | decide +kernel

theorem ok_root_3_2_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_4.r suffix12637 = some suffix12783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.l T4_2.l T5_4.r ([0, 3388328366875613850, 0, 2957982360715485190, 5, 4151384226136069702, 4608820307506255778, 15, 3416984853928677382, 15, 5, 15, 5, 4607962868481481362, 0, 4608774956369938074, 4609844832520361426, 4033202171778368310, 5, 4175864076305439162, 15, 4608296059102136298, 4528606927741190470, 3790370421820747790, 4609548953629884534, 3967908135858872318, 0, 115, 15, 15, 15, 831, 4607409511812189462, 1311, 15, 15, 15, 15, 115, 115, 115, 15, 15, 15, 15, 15, 5, 2685191861424889086, 15, 15, 15, 15, 15, 2009788505349512854, 15, 2837619296292290558, 15, 4472081183053008238, 0, 4609264581914613730, 15, 15, 4609651683043030550, 15, 15, 21, 15, 15, 15, 15, 4607460802954488746, 15, 4210873152048020846, 15, 4609211908829947462, 15, 15, 15, 15, 3688455457142918886, 15, 15, 0, 831, 831, 831, 4609714273072268990, 0, 4608583912623895398, 4589175563336682266, 5, 5, 3262438529925388058, 3379506204320470370, 2784297072357023006, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 2081613003148754606, 15, 15, 15, 15, 15, 15, 3670441588225736158, 0, 15, 15, 3625405226678959702, 15, 5, 15, 3706470264734375302, 15, 15, 15, 15, 15, 2810369069168525310, 15, 3440757667039456910, 15, 5, 15, 2531532852634328678, 15, 15, 2433337454078466546, 15, 15, 15, 15, 5, 15, 2738197160574566350, 15, 2658939673329539306, 3752307230322464762] ++ tail) = some tail from by
      intro tail
      rfl) suffix12783
  | decide +kernel

theorem ok_root_3_2_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_4.l suffix12783 = some suffix12783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12783
  | decide +kernel

theorem ok_root_3_2_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_4.r suffix12783 = some suffix12796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.l T4_2.r T5_4.r ([0, 4608836615796516058, 0, 21, 4581761716621178242, 15, 21, 4608165102716474786, 4608032516624237986, 3895620697784028182, 4580167421017454930, 4607285062732204122, 4607277735466735306] ++ tail) = some tail from by
      intro tail
      rfl) suffix12796
  | decide +kernel

theorem ok_root_3_2_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_4.l suffix12796 = some suffix12796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12796
  | decide +kernel

theorem ok_root_3_2_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_4.r suffix12796 = some suffix12797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.r T4_2.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12797
  | decide +kernel

theorem ok_root_3_2_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_4.l suffix12797 = some suffix12797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12797
  | decide +kernel

theorem ok_root_3_2_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_4.r suffix12797 = some suffix12797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.l T3_3.r T4_2.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12797
  | decide +kernel

theorem ok_root_3_2_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_4.l suffix12797 = some suffix12797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12797
  | decide +kernel

theorem ok_root_3_2_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_4.r suffix12797 = some suffix12953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.l T4_2.l T5_4.r ([0, 3440942792045940734, 0, 115, 15, 15, 15, 115, 115, 115, 15, 115, 15, 115, 15, 115, 115, 115, 115, 15, 15, 15, 15, 2189523265352843262, 15, 115, 15, 115, 15, 15, 15, 115, 115, 115, 15, 3886613505698237966, 0, 15, 15, 115, 15, 115, 15, 15, 115, 15, 115, 15, 115, 15, 115, 15, 15, 15, 15, 3449764642197426062, 15, 3859591478278442558, 15, 15, 15, 15, 15, 115, 15, 3643418859188948678, 15, 0, 115, 115, 115, 115, 831, 831, 831, 115, 0, 115, 115, 4609089522759608186, 4427044670550199382, 115, 3949663436189609438, 2837996823063441086, 3715476710673288806, 2973316107095608566, 3706716222820822214, 2864509064569151486, 0, 15, 15, 15, 15, 1775526557868654374, 15, 2234348190022041598, 15, 1865325622093434878, 15, 15, 15, 15, 2369367882620833790, 15, 5, 15, 15, 15, 15, 1847390638052949806, 15, 15, 15, 15, 1397527654638853718, 15, 3341678660096912918, 0, 15, 15, 15, 15, 15, 15, 3287635176281960206, 15, 15, 15, 15, 15, 2819393198569000958, 15, 3206570322641923918, 15, 15, 15, 15, 15, 2279190698249633790, 15, 2774225562062974950, 15, 15, 15, 15, 15, 2396213601700646910, 15, 2801246927643561950, 15, 3951517054330214830, 3652427738768128994, 2324288249370218494, 3080469915629342294, 2630656332349574774, 3287635876143492470] ++ tail) = some tail from by
      intro tail
      rfl) suffix12953
  | decide +kernel

theorem ok_root_3_2_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_4.l suffix12953 = some suffix12953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12953
  | decide +kernel

theorem ok_root_3_2_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_4.r suffix12953 = some suffix12985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.l T4_2.r T5_4.r ([0, 4607302387180014346, 4607355833534900570, 4057749484152507542, 0, 3571361274361278030, 15, 15, 3616397365048782342, 15, 4400022635257170906, 3440756979472412310, 15, 15, 15, 4003706245749787918, 3080469636762455806, 15, 15, 3125505727458324158, 15, 3670440543845969134, 17, 15, 15, 15, 15, 4057749545543797370, 3958671409934019122, 3472282331990191246, 17, 3580369066413779930] ++ tail) = some tail from by
      intro tail
      rfl) suffix12985
  | decide +kernel

theorem ok_root_3_2_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_4.l suffix12985 = some suffix12985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12985
  | decide +kernel

theorem ok_root_3_2_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_4.r suffix12985 = some suffix12987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.r T4_2.l T5_4.r ([0, 3769706399203735994] ++ tail) = some tail from by
      intro tail
      rfl) suffix12987
  | decide +kernel

theorem ok_root_3_2_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_4.l suffix12987 = some suffix12987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.l.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12987
  | decide +kernel

theorem ok_root_3_2_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_4.r suffix12987 = some suffix12988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_4.r.v) T1_0.r T2_9.r T3_3.r T4_2.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12988
  | decide +kernel

theorem ok_root_3_2_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_3.v).add T4_2.v).add T5_4.v) T1_0 T2_9 T3_3 T4_2 T5_4 suffix12556 = some suffix12988 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_3 T4_2 T5_4 suffix12557 = some suffix12988
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12557)
            · exact ok_root_3_2_4_b0
            · exact ok_root_3_2_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12595)
            · exact ok_root_3_2_4_b2
            · exact ok_root_3_2_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_3_2_4_b4
            · exact ok_root_3_2_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_3_2_4_b6
            · exact ok_root_3_2_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
            · exact ok_root_3_2_4_b8
            · exact ok_root_3_2_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12635)
            · exact ok_root_3_2_4_b10
            · exact ok_root_3_2_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
            · exact ok_root_3_2_4_b12
            · exact ok_root_3_2_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12636)
            · exact ok_root_3_2_4_b14
            · exact ok_root_3_2_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12637)
            · exact ok_root_3_2_4_b16
            · exact ok_root_3_2_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12783)
            · exact ok_root_3_2_4_b18
            · exact ok_root_3_2_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12796)
            · exact ok_root_3_2_4_b20
            · exact ok_root_3_2_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
            · exact ok_root_3_2_4_b22
            · exact ok_root_3_2_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12985)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12797)
            · exact ok_root_3_2_4_b24
            · exact ok_root_3_2_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12953)
            · exact ok_root_3_2_4_b26
            · exact ok_root_3_2_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12985)
            · exact ok_root_3_2_4_b28
            · exact ok_root_3_2_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
            · exact ok_root_3_2_4_b30
            · exact ok_root_3_2_4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
