import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_9_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_9.r T5_3.l suffix13253 = some suffix13253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_9.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13253
  | decide +kernel

theorem ok_root_9_9_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_9.r T5_3.r suffix13253 = some suffix13253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13253
  | decide +kernel

theorem ok_root_9_9_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_9.l T5_3.l suffix13253 = some suffix13254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_9.l T5_3.l ([3799824230982772234] ++ tail) = some tail from by
      intro tail
      rfl) suffix13254
  | decide +kernel

theorem ok_root_9_9_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_9.l T5_3.r suffix13254 = some suffix13254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13254
  | decide +kernel

theorem ok_root_9_9_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_9.r T5_3.l suffix13254 = some suffix13383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.l T4_9.r T5_3.l ([0, 3426016665935406850, 4610560511561901218, 0, 11, 11, 11, 11, 11, 11, 11, 4609188476624861202, 4609935860619016506, 13, 13, 3272085039036458842, 13, 3783019337203033114, 4611330954673963486, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 3363375288948959482, 4610723822860678914, 2814006503498904914, 3755716222422655406, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 3417198582864955034] ++ tail) = some tail from by
      intro tail
      rfl) suffix13383
  | decide +kernel

theorem ok_root_9_9_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_9.r T5_3.r suffix13383 = some suffix13397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.l T4_9.r T5_3.r ([0, 4609084258999547594, 4609487166279746794, 4609338865034662978, 4511014741213091514, 21, 4609770851741881474, 21, 4610140072656868882, 4286834094557388806, 4610341099433017758, 4609955089179611574, 4610714623821251634, 4610262728845038566] ++ tail) = some tail from by
      intro tail
      rfl) suffix13397
  | decide +kernel

theorem ok_root_9_9_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_9.l T5_3.l suffix13397 = some suffix13397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13397
  | decide +kernel

theorem ok_root_9_9_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_9.l T5_3.r suffix13397 = some suffix13397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13397
  | decide +kernel

theorem ok_root_9_9_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_9.r T5_3.l suffix13397 = some suffix13398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_9.r T4_9.r T5_3.l ([3493509087752800658] ++ tail) = some tail from by
      intro tail
      rfl) suffix13398
  | decide +kernel

theorem ok_root_9_9_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_9.r T5_3.r suffix13398 = some suffix13399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_9.r T4_9.r T5_3.r ([4610723085207836666] ++ tail) = some tail from by
      intro tail
      rfl) suffix13399
  | decide +kernel

theorem ok_root_9_9_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_9.l T5_3.l suffix13399 = some suffix13399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13399
  | decide +kernel

theorem ok_root_9_9_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_9.l T5_3.r suffix13399 = some suffix13399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13399
  | decide +kernel

theorem ok_root_9_9_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_9.r T5_3.l suffix13399 = some suffix13435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.l T4_9.r T5_3.l ([0, 3682742819179386738, 4376025075950818898, 3593430705131955346, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4610673536045274194, 3530257104916318146, 4610972401084233234, 3075279717329249650, 3890405492963615622, 9, 3764286892167734610] ++ tail) = some tail from by
      intro tail
      rfl) suffix13435
  | decide +kernel

theorem ok_root_9_9_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_9.r T5_3.r suffix13435 = some suffix13436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.l T4_9.r T5_3.r ([4520429844219041034] ++ tail) = some tail from by
      intro tail
      rfl) suffix13436
  | decide +kernel

theorem ok_root_9_9_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_9.l T5_3.l suffix13436 = some suffix13436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13436
  | decide +kernel

theorem ok_root_9_9_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_9.l T5_3.r suffix13436 = some suffix13436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13436
  | decide +kernel

theorem ok_root_9_9_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_9.r T5_3.l suffix13436 = some suffix13437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.l T3_9.r T4_9.r T5_3.l ([3538965194058234474] ++ tail) = some tail from by
      intro tail
      rfl) suffix13437
  | decide +kernel

theorem ok_root_9_9_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_9.r T5_3.r suffix13437 = some suffix13437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.l T3_9.r T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13437
  | decide +kernel

theorem ok_root_9_9_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_9.l T5_3.l suffix13437 = some suffix13437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13437
  | decide +kernel

theorem ok_root_9_9_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_9.l T5_3.r suffix13437 = some suffix13437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13437
  | decide +kernel

theorem ok_root_9_9_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_9.r T5_3.l suffix13437 = some suffix13581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_9.r T5_3.l ([0, 3337164274856084262, 4206359707346010206, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4138803681042164526, 4610970091114280934, 2832760176769356518, 3530818746110033942, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2760703883883860134, 11, 11, 11, 11, 11, 11, 2499141557222971074, 3557839639666926518, 2796724296178459566, 3819050937844949150, 2841707266785658274, 3746913886894981982, 2247293002260558670, 3102977541387665454, 2364386287553762610, 3166027618233918126] ++ tail) = some tail from by
      intro tail
      rfl) suffix13581
  | decide +kernel

theorem ok_root_9_9_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_9.r T5_3.r suffix13581 = some suffix13596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_9.r T5_3.r ([0, 4610545431075287502, 4610167448560603662, 4610743128218260446, 3764408570123321350, 4079484605300523014, 4295231369825746950, 4611489422114087182, 4610769018986164598, 4304842002015641606, 4611412188749066598, 3557190777440395270, 3791000027021336582, 4053193443065462790, 4304814978731524102] ++ tail) = some tail from by
      intro tail
      rfl) suffix13596
  | decide +kernel

theorem ok_root_9_9_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_9.l T5_3.l suffix13596 = some suffix13596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13596
  | decide +kernel

theorem ok_root_9_9_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_9.l T5_3.r suffix13596 = some suffix13596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13596
  | decide +kernel

theorem ok_root_9_9_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_9.r T5_3.l suffix13596 = some suffix13597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_9.r T5_3.l ([3864040106811410738] ++ tail) = some tail from by
      intro tail
      rfl) suffix13597
  | decide +kernel

theorem ok_root_9_9_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_9.r T5_3.r suffix13597 = some suffix13598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_9.r T5_3.r ([4611366199601919394] ++ tail) = some tail from by
      intro tail
      rfl) suffix13598
  | decide +kernel

theorem ok_root_9_9_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_9.v).add T5_3.v) T1_2 T2_1 T3_9 T4_9 T5_3 suffix13205 = some suffix13598 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_9 T4_9 T5_3 suffix13206 = some suffix13598
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13399)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13206)
            · exact ok_root_9_9_3_b0
            · exact ok_root_9_9_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13251)
            · exact ok_root_9_9_3_b2
            · exact ok_root_9_9_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
            · exact ok_root_9_9_3_b4
            · exact ok_root_9_9_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
            · exact ok_root_9_9_3_b6
            · exact ok_root_9_9_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13254)
            · exact ok_root_9_9_3_b8
            · exact ok_root_9_9_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13383)
            · exact ok_root_9_9_3_b10
            · exact ok_root_9_9_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13397)
            · exact ok_root_9_9_3_b12
            · exact ok_root_9_9_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13398)
            · exact ok_root_9_9_3_b14
            · exact ok_root_9_9_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13399)
            · exact ok_root_9_9_3_b16
            · exact ok_root_9_9_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13435)
            · exact ok_root_9_9_3_b18
            · exact ok_root_9_9_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
            · exact ok_root_9_9_3_b20
            · exact ok_root_9_9_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
            · exact ok_root_9_9_3_b22
            · exact ok_root_9_9_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13437)
            · exact ok_root_9_9_3_b24
            · exact ok_root_9_9_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13581)
            · exact ok_root_9_9_3_b26
            · exact ok_root_9_9_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
            · exact ok_root_9_9_3_b28
            · exact ok_root_9_9_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13597)
            · exact ok_root_9_9_3_b30
            · exact ok_root_9_9_3_b31

theorem ok_root_9_9_4 : run_root_9_9 T5_4 suffix13598 = some suffix13601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_4 ([0, 4609743940714066446, 4177856416910782470] ++ tail) = some tail from by
      intro tail
      rfl) suffix13601
  | decide +kernel

theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix13601 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_5 ([3942701512623329286] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_9_6 : run_root_9_9 T5_6 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_9_7 : run_root_9_9 T5_7 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_9_8 : run_root_9_9 T5_8 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_9_9 : run_root_9_9 T5_9 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_9_10 : run_root_9_9 T5_10 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_9_11 : run_root_9_9 T5_11 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix13126 = some suffix13602 := by
  have h12 : allH [] run_root_9_9 suffix13602 = some suffix13602 := rfl
  have h11 := prepend (f := run_root_9_9) ok_root_9_9_11 h12
  have h10 := prepend (f := run_root_9_9) ok_root_9_9_10 h11
  have h9 := prepend (f := run_root_9_9) ok_root_9_9_9 h10
  have h8 := prepend (f := run_root_9_9) ok_root_9_9_8 h9
  have h7 := prepend (f := run_root_9_9) ok_root_9_9_7 h8
  have h6 := prepend (f := run_root_9_9) ok_root_9_9_6 h7
  have h5 := prepend (f := run_root_9_9) ok_root_9_9_5 h6
  have h4 := prepend (f := run_root_9_9) ok_root_9_9_4 h5
  have h3 := prepend (f := run_root_9_9) ok_root_9_9_3 h4
  have h2 := prepend (f := run_root_9_9) ok_root_9_9_2 h3
  have h1 := prepend (f := run_root_9_9) ok_root_9_9_1 h2
  have h0 := prepend (f := run_root_9_9) ok_root_9_9_0 h1
  exact h0

noncomputable def run_root_9_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_10.v).add v.v) T1_2 T2_1 T3_9 T4_10 v

theorem ok_root_9_10_0 : run_root_9_10 T5_0 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_10_1 : run_root_9_10 T5_1 suffix13602 = some suffix13602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13602
  | decide +kernel

theorem ok_root_9_10_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_2.l suffix13603 = some suffix13603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13603
  | decide +kernel

theorem ok_root_9_10_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_2.r suffix13603 = some suffix13641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_2.r ([0, 2621785681673629694, 0, 643, 11, 643, 643, 2459394603599454206, 1236554763163852582, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 643, 643, 11, 643, 11, 2497703653727309822] ++ tail) = some tail from by
      intro tail
      rfl) suffix13641
  | decide +kernel

theorem ok_root_9_10_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_2.l suffix13641 = some suffix13641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13641
  | decide +kernel

theorem ok_root_9_10_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_2.r suffix13641 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_2.l suffix13642 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_2.r suffix13642 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_2.l suffix13642 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_2.r suffix13642 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_9.r T4_10.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_2.l suffix13642 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_2.r suffix13642 = some suffix13681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.l T4_10.l T5_2.r ([0, 2073318297690524814, 1254674715385265214, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 11, 11, 11, 643, 11, 11, 11, 11, 11, 1966313825177865254, 1415854324628115254, 1542808334882699954, 979084325850070318] ++ tail) = some tail from by
      intro tail
      rfl) suffix13681
  | decide +kernel

theorem ok_root_9_10_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_2.l suffix13681 = some suffix13681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13681
  | decide +kernel

theorem ok_root_9_10_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_2.r suffix13681 = some suffix13682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.l T4_10.r T5_2.r ([1014212133244252158] ++ tail) = some tail from by
      intro tail
      rfl) suffix13682
  | decide +kernel

theorem ok_root_9_10_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_2.l suffix13682 = some suffix13682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13682
  | decide +kernel

theorem ok_root_9_10_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_2.r suffix13682 = some suffix13682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.r T4_10.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13682
  | decide +kernel

theorem ok_root_9_10_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_2.l suffix13682 = some suffix13682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13682
  | decide +kernel

theorem ok_root_9_10_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_2.r suffix13682 = some suffix13682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_9.r T4_10.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13682
  | decide +kernel

theorem ok_root_9_10_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_2.l suffix13682 = some suffix13683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_2.l ([1142728756946693558] ++ tail) = some tail from by
      intro tail
      rfl) suffix13683
  | decide +kernel

theorem ok_root_9_10_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_2.r suffix13683 = some suffix13825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.l T4_10.l T5_2.r ([0, 1759713333141318742, 0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 997681509989568510, 0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 630025183540543046, 0, 11, 11, 643, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 11, 643, 11, 643, 11, 205257935817056254, 0, 643, 643, 643, 643, 643, 11, 643, 643, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 2129575103260978430, 0, 643, 643, 9, 9, 1921483486797769642, 2011792746223373274, 1219910049400543786, 0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 9, 9, 643, 643, 8230609121475982, 0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 2048458383813888418, 1237599473503628542] ++ tail) = some tail from by
      intro tail
      rfl) suffix13825
  | decide +kernel

theorem ok_root_9_10_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_2.l suffix13825 = some suffix13825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13825
  | decide +kernel

theorem ok_root_9_10_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_2.r suffix13825 = some suffix13838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.l T4_10.r T5_2.r ([0, 1748151832876871678, 0, 643, 643, 643, 643, 1114389673986715646, 969535263063134206, 7197258314513926, 159801466224545790, 231093758154977278, 475501731529232382] ++ tail) = some tail from by
      intro tail
      rfl) suffix13838
  | decide +kernel

theorem ok_root_9_10_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_2.l suffix13838 = some suffix13838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13838
  | decide +kernel

theorem ok_root_9_10_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_2.r suffix13838 = some suffix13839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.r T4_10.l T5_2.r ([2282443065318247798] ++ tail) = some tail from by
      intro tail
      rfl) suffix13839
  | decide +kernel

theorem ok_root_9_10_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_2.l suffix13839 = some suffix13839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13839
  | decide +kernel

theorem ok_root_9_10_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_2.r suffix13839 = some suffix13839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_9.r T4_10.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13839
  | decide +kernel

theorem ok_root_9_10_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_2.l suffix13839 = some suffix13839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13839
  | decide +kernel

theorem ok_root_9_10_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_2.r suffix13839 = some suffix13987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_2.r ([0, 530593530955856958, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 643, 11, 11, 11, 643, 11, 11, 11, 431294755209476554, 11, 11, 11, 11, 11, 7248373626871358, 0, 643, 11, 643, 643, 643, 11, 643, 643, 11, 643, 643, 11, 11, 11, 643, 11, 643, 643, 643, 11, 643, 643, 643, 11, 643, 643, 643, 11, 643, 643, 1472074551217273878, 0, 11, 11, 11, 643, 11, 643, 1025677229410613754, 169210448568851726, 1417529979301018194, 781946288268934286, 378149343720372858, 0, 1143911093286827594, 643, 643, 271, 1193450598976747194, 11, 643, 643, 891506848010598090, 11, 557853336213125186, 271, 11, 584936369155995794, 11, 9, 1823955426966041698, 909724127328081522, 643, 9, 963767228350412514, 643, 1454659819762496690, 693322316569900786, 271, 1490688522266973482, 999795913918371386, 7948473890143246, 0, 643, 643, 643, 643, 643, 643, 643, 643, 1067, 271, 1067, 643, 260246076177512986, 643, 7565058854804370, 643, 450057718137354242, 643, 80296240247470522, 643, 468151156871264354, 643, 98380870020233738, 643, 368702409460938842, 271, 53072109424867778, 643, 395776654909110434, 643, 80146354881427978, 643, 1328558587361139162, 8669456414301686, 639225820753164362, 7886519607786218, 801636358165551506, 8290521252199446] ++ tail) = some tail from by
      intro tail
      rfl) suffix13987
  | decide +kernel

theorem ok_root_9_10_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_2.l suffix13987 = some suffix13987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13987
  | decide +kernel

theorem ok_root_9_10_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_2.r suffix13987 = some suffix13997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_2.r ([0, 275952330294988798, 537591777803743230, 6237116026879598, 6889189562940838, 6256103288221262, 7240663757172398, 7038199636737070, 21, 7301657166937334] ++ tail) = some tail from by
      intro tail
      rfl) suffix13997
  | decide +kernel

theorem ok_root_9_10_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_2.l suffix13997 = some suffix13997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13997
  | decide +kernel

theorem ok_root_9_10_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_2.r suffix13997 = some suffix13998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_2.r ([1796500850146200934] ++ tail) = some tail from by
      intro tail
      rfl) suffix13998
  | decide +kernel

theorem ok_root_9_10_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_2.l suffix13998 = some suffix13998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13998
  | decide +kernel

theorem ok_root_9_10_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_2.r suffix13998 = some suffix13999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13999
  | decide +kernel

theorem ok_root_9_10_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_10.v).add T5_2.v) T1_2 T2_1 T3_9 T4_10 T5_2 suffix13602 = some suffix13999 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_9 T4_10 T5_2 suffix13603 = some suffix13999
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13603)
            · exact ok_root_9_10_2_b0
            · exact ok_root_9_10_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
            · exact ok_root_9_10_2_b2
            · exact ok_root_9_10_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
            · exact ok_root_9_10_2_b4
            · exact ok_root_9_10_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
            · exact ok_root_9_10_2_b6
            · exact ok_root_9_10_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13642)
            · exact ok_root_9_10_2_b8
            · exact ok_root_9_10_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13681)
            · exact ok_root_9_10_2_b10
            · exact ok_root_9_10_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
            · exact ok_root_9_10_2_b12
            · exact ok_root_9_10_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13682)
            · exact ok_root_9_10_2_b14
            · exact ok_root_9_10_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13838)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13683)
            · exact ok_root_9_10_2_b16
            · exact ok_root_9_10_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13825)
            · exact ok_root_9_10_2_b18
            · exact ok_root_9_10_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13838)
            · exact ok_root_9_10_2_b20
            · exact ok_root_9_10_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
            · exact ok_root_9_10_2_b22
            · exact ok_root_9_10_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
            · exact ok_root_9_10_2_b24
            · exact ok_root_9_10_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13987)
            · exact ok_root_9_10_2_b26
            · exact ok_root_9_10_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13997)
            · exact ok_root_9_10_2_b28
            · exact ok_root_9_10_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13998)
            · exact ok_root_9_10_2_b30
            · exact ok_root_9_10_2_b31

theorem ok_root_9_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_3.l suffix14000 = some suffix14095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_3.l ([0, 3832569144839225086, 3887352302553537330, 2864295808978566606, 3431750006204472494, 4608486152465866718, 3717038779299535282, 3278936104014716390, 3450644695997225778, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 11, 11, 11, 11, 643, 643, 11, 11, 11, 11, 643, 643, 11, 11, 643, 11, 11, 643, 11, 11, 11, 11, 11, 3499752970235419670, 3758210867524354046, 3798481173299075610, 3099072481869234174, 3423860081794489282] ++ tail) = some tail from by
      intro tail
      rfl) suffix14095
  | decide +kernel

theorem ok_root_9_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_3.r suffix14095 = some suffix14099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_10.l T5_3.r ([0, 3897208925384087690, 3608349654745356850, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix14099
  | decide +kernel

theorem ok_root_9_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_3.l suffix14099 = some suffix14102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_3.l ([0, 2422943509101141590, 3044440738697149726] ++ tail) = some tail from by
      intro tail
      rfl) suffix14102
  | decide +kernel

theorem ok_root_9_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_3.r suffix14102 = some suffix14103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.l T4_10.r T5_3.r ([3216760598666681098] ++ tail) = some tail from by
      intro tail
      rfl) suffix14103
  | decide +kernel

theorem ok_root_9_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_3.l suffix14103 = some suffix14104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_3.l ([3474995171416874038] ++ tail) = some tail from by
      intro tail
      rfl) suffix14104
  | decide +kernel

theorem ok_root_9_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_3.r suffix14104 = some suffix14104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_9.r T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14104
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
