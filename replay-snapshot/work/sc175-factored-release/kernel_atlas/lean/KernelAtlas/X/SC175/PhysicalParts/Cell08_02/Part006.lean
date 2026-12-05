import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_02.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.r T4_10.l T5_9.l suffix7174 = some suffix7189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.r T4_10.l T5_9.l ([0, 4304814978731524102, 4610769018986164598, 3791000027021336582, 4295231369825746950, 4610167448560603662, 4053193443065462790, 4611489422114087182, 4611412188749066598, 4610743128218260446, 3557190777440395270, 4079484605300523014, 4304842002015641606, 4610545431075287502, 3764408570123321350] ++ tail) = some tail from by
      intro tail
      rfl) suffix7189
  | decide +kernel

theorem ok_root_2_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.r T4_10.l T5_9.r suffix7189 = some suffix7203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.r T4_10.l T5_9.r ([0, 4610262728845038566, 4609955089179611574, 4609338865034662978, 21, 4610714623821251634, 4511014741213091514, 4610140072656868882, 4610341099433017758, 4609487166279746794, 4609770851741881474, 4609084258999547594, 4286834094557388806, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7203
  | decide +kernel

theorem ok_root_2_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.r T4_10.r T5_9.l suffix7203 = some suffix7204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.r T4_10.r T5_9.l ([4520429844219041034] ++ tail) = some tail from by
      intro tail
      rfl) suffix7204
  | decide +kernel

theorem ok_root_2_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.r T4_10.r T5_9.r suffix7204 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.r T4_10.r T5_9.r ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.l T4_10.l T5_9.l suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.l T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.l T4_10.l T5_9.r suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.l T4_10.r T5_9.l suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.l T4_10.r T5_9.r suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.r T4_10.l T5_9.l suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.r T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.r T4_10.l T5_9.r suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.r T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.r T4_10.r T5_9.l suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.r T4_10.r T5_9.r suffix7206 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.r T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_2_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.l T4_10.l T5_9.l suffix7206 = some suffix7207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.l T4_10.l T5_9.l ([3864040106811410738] ++ tail) = some tail from by
      intro tail
      rfl) suffix7207
  | decide +kernel

theorem ok_root_2_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.l T4_10.l T5_9.r suffix7207 = some suffix7208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.l T4_10.l T5_9.r ([3493509087752800658] ++ tail) = some tail from by
      intro tail
      rfl) suffix7208
  | decide +kernel

theorem ok_root_2_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.l T4_10.r T5_9.l suffix7208 = some suffix7209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.l T4_10.r T5_9.l ([3538965194058234474] ++ tail) = some tail from by
      intro tail
      rfl) suffix7209
  | decide +kernel

theorem ok_root_2_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.l T4_10.r T5_9.r suffix7209 = some suffix7209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7209
  | decide +kernel

theorem ok_root_2_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.r T4_10.l T5_9.l suffix7209 = some suffix7353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.r T4_10.l T5_9.l ([0, 3166027618233918126, 3557839639666926518, 3746913886894981982, 4610970091114280934, 3102977541387665454, 0, 535, 535, 535, 535, 327, 327, 327, 327, 535, 535, 535, 535, 535, 535, 327, 535, 535, 535, 535, 535, 327, 327, 327, 327, 535, 535, 535, 535, 535, 535, 535, 535, 3819050937844949150, 0, 535, 535, 535, 535, 327, 327, 595, 535, 535, 535, 535, 3755930226125594630, 535, 4278207710846230534, 4611280620923703414, 535, 535, 535, 535, 327, 327, 535, 535, 535, 535, 535, 535, 535, 535, 3773953618011275430, 535, 3530818746110033942, 4206359707346010206, 2364386287553762610, 2499141557222971074, 2841707266785658274, 4138803681042164526, 2247293002260558670, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 2796724296178459566, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 2832760176769356518, 3337164274856084262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7353
  | decide +kernel

theorem ok_root_2_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.r T4_10.l T5_9.r suffix7353 = some suffix7482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.r T4_10.l T5_9.r ([0, 3417198582864955034, 13, 4610723822860678914, 4609935860619016506, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 3272085039036458842, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 4609188476624861202, 3755716222422655406, 13, 4611330954673963486, 4610560511561901218, 13, 3363375288948959482, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 13, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 0, 535, 535, 535, 535, 535, 535, 535, 2814006503498904914, 3783019337203033114, 3426016665935406850] ++ tail) = some tail from by
      intro tail
      rfl) suffix7482
  | decide +kernel

theorem ok_root_2_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.r T4_10.r T5_9.l suffix7482 = some suffix7518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.r T4_10.r T5_9.l ([0, 3764286892167734610, 4610972401084233234, 3890405492963615622, 4610673536045274194, 4376025075950818898, 9, 3530257104916318146, 3075279717329249650, 0, 551, 535, 551, 595, 551, 535, 551, 551, 535, 551, 535, 595, 551, 535, 551, 551, 551, 535, 551, 551, 535, 551, 535, 551, 3682742819179386738, 3593430705131955346] ++ tail) = some tail from by
      intro tail
      rfl) suffix7518
  | decide +kernel

theorem ok_root_2_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.r T4_10.r T5_9.r suffix7518 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.r T4_10.r T5_9.r ([0, 4375918162290415642, 0, 595, 595, 595, 535, 535, 535, 535, 595, 595, 535, 535, 4419783970095372522, 21, 4611076081863531082, 0, 535, 535, 595, 535, 535, 595, 535, 535, 535, 535, 595, 535, 535, 595, 535, 535, 535, 535, 535, 535, 535, 595, 535, 4609109340196052222, 4384662169476667738, 4557499293687612634, 4610582818816477018] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_2_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.l T4_10.l T5_9.l suffix7563 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.l T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_2_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.l T4_10.l T5_9.r suffix7563 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_2_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.l T4_10.r T5_9.l suffix7563 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_2_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.l T4_10.r T5_9.r suffix7563 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_2_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.r T4_10.l T5_9.l suffix7563 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.r T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_2_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.r T4_10.l T5_9.r suffix7563 = some suffix7564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.r T4_10.l T5_9.r ([3799824230982772234] ++ tail) = some tail from by
      intro tail
      rfl) suffix7564
  | decide +kernel

theorem ok_root_2_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.r T4_10.r T5_9.l suffix7564 = some suffix7564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7564
  | decide +kernel

theorem ok_root_2_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.r T4_10.r T5_9.r suffix7564 = some suffix7564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.r T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7564
  | decide +kernel

theorem ok_root_2_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_2.v).add T4_10.v).add T5_9.v) T1_8 T2_2 T3_2 T4_10 T5_9 suffix7171 = some suffix7564 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_2 T3_2 T4_10 T5_9 suffix7172 = some suffix7564
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
            · exact ok_root_2_10_9_b0
            · exact ok_root_2_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
            · exact ok_root_2_10_9_b2
            · exact ok_root_2_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7189)
            · exact ok_root_2_10_9_b4
            · exact ok_root_2_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
            · exact ok_root_2_10_9_b6
            · exact ok_root_2_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b8
            · exact ok_root_2_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b10
            · exact ok_root_2_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b12
            · exact ok_root_2_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b14
            · exact ok_root_2_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7207)
            · exact ok_root_2_10_9_b16
            · exact ok_root_2_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7209)
            · exact ok_root_2_10_9_b18
            · exact ok_root_2_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7353)
            · exact ok_root_2_10_9_b20
            · exact ok_root_2_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7518)
            · exact ok_root_2_10_9_b22
            · exact ok_root_2_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_10_9_b24
            · exact ok_root_2_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_10_9_b26
            · exact ok_root_2_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_10_9_b28
            · exact ok_root_2_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
            · exact ok_root_2_10_9_b30
            · exact ok_root_2_10_9_b31

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix7564 = some suffix7568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([0, 4600215921142724418, 3492523926081235194, 4609038582022978242] ++ tail) = some tail from by
      intro tail
      rfl) suffix7568
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix7568 = some suffix7568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7568
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix7166 = some suffix7568 := by
  have h12 : allH [] run_root_2_10 suffix7568 = some suffix7568 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix7568 = some suffix7570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7570
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix6998 = some suffix7570 := by
  have h12 : allH [] run_root_2 suffix7570 = some suffix7570 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_2.v).add T3_3.v).add v.v) T1_8 T2_2 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix7570 = some suffix7572 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 1624998303760416702] ++ tail) = some tail from by
      intro tail
      rfl) suffix7572
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix7572 = some suffix7574 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7574
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix7574 = some suffix7575 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7575
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix7575 = some suffix7575 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7575
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix7575 = some suffix7578 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7578
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix7578 = some suffix7579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([3636533560739776106] ++ tail) = some tail from by
      intro tail
      rfl) suffix7579
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix7579 = some suffix7579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7579
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix7579 = some suffix7579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7579
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix7579 = some suffix7579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7579
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix7579 = some suffix7619 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([0, 2354197376638398470, 0, 0, 1, 2966721371925454854, 1, 0, 3529037972892917766, 3272622150572294150, 3307902730498818838, 2920919892967337990, 3199244911710105734, 1, 3037389716651237382, 0, 2381838411481034758, 2444843842855923718, 1, 2291220821327720454, 1661692805191299422, 1697280947835106142, 1588904938644173318, 0, 2507115217116623678, 2560472317644781074, 2344809846525636614, 2433975704387810362, 2913191249013403790, 1957614489666238018, 1678312148234564706, 1938834831630046946, 2371587184452988934, 2758209721641381894, 0, 4005221801203835790, 3824159771354746958, 3127512454279096106, 3387538210702168926, 3600082551930251386] ++ tail) = some tail from by
      intro tail
      rfl) suffix7619
  | decide +kernel

noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_3.v).add T4_10.v).add v.v) T1_8 T2_2 T3_3 T4_10 v

theorem ok_root_3_10_0 : run_root_3_10 T5_0 suffix7619 = some suffix7620 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_0 ([4077913057744213938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7620
  | decide +kernel

theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix7620 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_1 ([3281287629483546562] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix7621 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix7621 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix7621 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix7621 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix7621 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix7621 = some suffix7621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7621
  | decide +kernel

theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix7621 = some suffix7626 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_8 ([0, 3029403567332368390, 2705729444922822662, 2966643982775813226, 2470922149207957510] ++ tail) = some tail from by
      intro tail
      rfl) suffix7626
  | decide +kernel

theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.l T4_10.l T5_9.l suffix7627 = some suffix7639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.l T4_10.l T5_9.l ([0, 1, 4546967632066940934, 3237057109638299654, 4037888049351458822, 3809014906097393670, 4403116128911630342, 3209468001286242310, 1, 3853333884105834502, 1, 3917118417112145926] ++ tail) = some tail from by
      intro tail
      rfl) suffix7639
  | decide +kernel

theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.l T4_10.l T5_9.r suffix7639 = some suffix7677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.l T4_10.l T5_9.r ([0, 4321373135805267974, 4608723405230998030, 4609278837829128822, 1, 4177477128576499718, 4608704666750616182, 0, 4609596127665271782, 21, 327, 4464548434174547410, 327, 4545824123179242962, 327, 21, 327, 327, 327, 327, 327, 21, 327, 327, 327, 4608433597589271906, 3582589051051802630, 4094674884878426398, 4608935747512360974, 4607673028062466982, 3718822569623994374, 4285958523489337350, 4466297752343961606, 21, 1, 3708988306494070790, 3907464508173287430, 4537264374189473798] ++ tail) = some tail from by
      intro tail
      rfl) suffix7677
  | decide +kernel

theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.l T4_10.r T5_9.l suffix7677 = some suffix7678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.l T4_10.r T5_9.l ([4474822295823597574] ++ tail) = some tail from by
      intro tail
      rfl) suffix7678
  | decide +kernel

theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.l T4_10.r T5_9.r suffix7678 = some suffix7683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.l T4_10.r T5_9.r ([0, 4609138542235374842, 21, 4608760456524714878, 4607752991121004050] ++ tail) = some tail from by
      intro tail
      rfl) suffix7683
  | decide +kernel

theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.r T4_10.l T5_9.l suffix7683 = some suffix7685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.r T4_10.l T5_9.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7685
  | decide +kernel

theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.r T4_10.l T5_9.r suffix7685 = some suffix7690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.r T4_10.l T5_9.r ([0, 1, 3598848458475962494, 3978159155299819526, 4183851092907033254] ++ tail) = some tail from by
      intro tail
      rfl) suffix7690
  | decide +kernel

theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.r T4_10.r T5_9.l suffix7690 = some suffix7690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7690
  | decide +kernel

theorem ok_root_3_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.r T4_10.r T5_9.r suffix7690 = some suffix7691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.r T4_10.r T5_9.r ([4355691934876786694] ++ tail) = some tail from by
      intro tail
      rfl) suffix7691
  | decide +kernel

theorem ok_root_3_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.l T4_10.l T5_9.l suffix7691 = some suffix7691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.l T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7691
  | decide +kernel

theorem ok_root_3_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.l T4_10.l T5_9.r suffix7691 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.l T4_10.l T5_9.r ([3799298162559254534] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.l T4_10.r T5_9.l suffix7692 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.l T4_10.r T5_9.r suffix7692 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.r T4_10.l T5_9.l suffix7692 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.r T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.r T4_10.l T5_9.r suffix7692 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.r T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.r T4_10.r T5_9.l suffix7692 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.r T4_10.r T5_9.r suffix7692 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.r T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_10_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.l suffix7693 = some suffix7694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.l ([2841197386752966662] ++ tail) = some tail from by
      intro tail
      rfl) suffix7694
  | decide +kernel

theorem ok_root_3_10_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.r suffix7694 = some suffix7727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.r ([0, 327, 327, 327, 327, 327, 327, 299, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix7727
  | decide +kernel

theorem ok_root_3_10_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.l suffix7727 = some suffix7728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.l ([3462730100701880326] ++ tail) = some tail from by
      intro tail
      rfl) suffix7728
  | decide +kernel

theorem ok_root_3_10_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.r suffix7728 = some suffix7761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.r ([0, 299, 327, 327, 327, 299, 299, 299, 299, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 299, 299, 299, 299, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix7761
  | decide +kernel

theorem ok_root_3_10_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.l suffix7761 = some suffix7762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.l ([2660666597197094918] ++ tail) = some tail from by
      intro tail
      rfl) suffix7762
  | decide +kernel

theorem ok_root_3_10_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.r suffix7762 = some suffix7787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.r ([0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix7787
  | decide +kernel

theorem ok_root_3_10_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.l suffix7787 = some suffix7788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.l ([3147047127308730374] ++ tail) = some tail from by
      intro tail
      rfl) suffix7788
  | decide +kernel

theorem ok_root_3_10_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.r suffix7788 = some suffix7819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 299, 299, 299, 299, 327, 327, 327, 299, 327, 327, 327, 327, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix7819
  | decide +kernel

theorem ok_root_3_10_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.l suffix7819 = some suffix7819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7819
  | decide +kernel

theorem ok_root_3_10_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.r suffix7819 = some suffix7820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.r ([3183435215975325702] ++ tail) = some tail from by
      intro tail
      rfl) suffix7820
  | decide +kernel

theorem ok_root_3_10_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.l suffix7820 = some suffix7820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7820
  | decide +kernel

theorem ok_root_3_10_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.r suffix7820 = some suffix7821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.r ([3737387487214166022] ++ tail) = some tail from by
      intro tail
      rfl) suffix7821
  | decide +kernel

theorem ok_root_3_10_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.l suffix7821 = some suffix7821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7821
  | decide +kernel

theorem ok_root_3_10_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.r suffix7821 = some suffix7822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.r ([2948852572194971654] ++ tail) = some tail from by
      intro tail
      rfl) suffix7822
  | decide +kernel

theorem ok_root_3_10_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.l suffix7822 = some suffix7822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7822
  | decide +kernel

theorem ok_root_3_10_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.r suffix7822 = some suffix7823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.r ([3381172271717974022] ++ tail) = some tail from by
      intro tail
      rfl) suffix7823
  | decide +kernel

theorem ok_root_3_10_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.l suffix7823 = some suffix7824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.l ([2121192573555609854] ++ tail) = some tail from by
      intro tail
      rfl) suffix7824
  | decide +kernel

theorem ok_root_3_10_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.r suffix7824 = some suffix7857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.r ([0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 535, 535, 327, 327, 327, 327, 327, 327, 1553738217688093550, 535, 535, 535, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix7857
  | decide +kernel

theorem ok_root_3_10_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.l suffix7857 = some suffix7858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.l ([2733683023973208398] ++ tail) = some tail from by
      intro tail
      rfl) suffix7858
  | decide +kernel

theorem ok_root_3_10_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.r suffix7858 = some suffix7891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.r ([0, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 535, 327, 327, 327, 327, 327, 535, 327, 551, 535, 327, 327, 327, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix7891
  | decide +kernel

theorem ok_root_3_10_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.l suffix7891 = some suffix7892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.l ([2030733991308046342] ++ tail) = some tail from by
      intro tail
      rfl) suffix7892
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
