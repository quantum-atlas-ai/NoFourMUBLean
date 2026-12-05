import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_10.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_5_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.r T4_5.l T5_6.l suffix5012 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.r T4_5.l T5_6.l ([2848113355471746922] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_10_5_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.r T4_5.l T5_6.r suffix5013 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.r T4_5.l T5_6.r ([2459260073737968474] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel

theorem ok_root_10_5_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.r T4_5.r T5_6.l suffix5014 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.r T4_5.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel

theorem ok_root_10_5_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.r T4_5.r T5_6.r suffix5014 = some suffix5015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.r T4_5.r T5_6.r ([2388781377478413210] ++ tail) = some tail from by
      intro tail
      rfl) suffix5015
  | decide +kernel

theorem ok_root_10_5_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.l T4_5.l T5_6.l suffix5015 = some suffix5160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.l T4_5.l T5_6.l ([0, 4131959283528269830, 4607437169521734254, 21, 0, 779, 779, 779, 779, 779, 779, 3227253409562886150, 3571853686917939206, 3674054154007691270, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 3799211880146821126, 0, 4402017944536675070, 4104050053402858962, 21, 4050165110113572394, 4366411205322608646, 4310982780558316518, 4609781635658117166, 779, 4365786785955976142, 4492688070923170286, 4302833062204413018, 1, 1367, 4204985056534335494, 1367, 21, 4319866834502374466, 4320143816699942098, 4356718031213171722, 4293781908229198978, 4419970770479182262, 4286032326280704006, 4483161902557639230, 4322086867598180358, 0, 779, 779, 779, 779, 779, 779, 21, 779, 779, 779, 779, 779, 779, 779, 779, 21, 779, 779, 3128491331922886662, 0, 1, 1367, 4608762587262849326, 779, 1367, 2255605594720858118, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 4022426477207601158, 4608665842755457706, 4428119904978210822, 1830485919195459910, 1857973335921521158, 1367, 3381234316680945670, 1367, 1367, 1, 1367, 3372278992410755078, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 2562307971731443718, 779, 779, 779, 4436053766559355798, 3634411053723521422, 3752540834330965522, 4608435593864417318, 0, 4608265658993582798, 0, 779, 779, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5160
  | decide +kernel

theorem ok_root_10_5_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.l suffix5161 = some suffix5162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.l ([3463275869241161698] ++ tail) = some tail from by
      intro tail
      rfl) suffix5162
  | decide +kernel

theorem ok_root_10_5_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.r suffix5162 = some suffix5163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5163
  | decide +kernel

theorem ok_root_10_5_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.l suffix5163 = some suffix5178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5178
  | decide +kernel

theorem ok_root_10_5_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.r suffix5178 = some suffix5179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.r ([3179548770543827642] ++ tail) = some tail from by
      intro tail
      rfl) suffix5179
  | decide +kernel

theorem ok_root_10_5_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.l suffix5179 = some suffix5180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.l ([2639116145682049058] ++ tail) = some tail from by
      intro tail
      rfl) suffix5180
  | decide +kernel

theorem ok_root_10_5_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.r suffix5180 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.r ([2359893002909796954] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_10_5_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.l suffix5181 = some suffix5182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.l ([4314945688562362146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5182
  | decide +kernel

theorem ok_root_10_5_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.r suffix5182 = some suffix5183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.r ([2377907100830116818] ++ tail) = some tail from by
      intro tail
      rfl) suffix5183
  | decide +kernel

theorem ok_root_10_5_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.l suffix5183 = some suffix5216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.l ([0, 3860305694766929898, 17, 3833477567965304834, 3679924026366499186, 3877660524216850418, 17, 779, 3449765302097885778, 4076958001053832762, 3878328820666734594, 4032053894526801530, 3851465526698055698, 1367, 3850700404589336642, 1367, 3823968991794174058, 17, 17, 3833416029673887778, 17, 3832571699820329018, 17, 3868890733322704986, 3404729254259513954, 4067889246327805546, 17, 4032009939823105690, 3851403979816704050, 4238661235077289306, 3850586046798526610, 4175883390119056850, 3832861867609430178] ++ tail) = some tail from by
      intro tail
      rfl) suffix5216
  | decide +kernel

theorem ok_root_10_5_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.r suffix5216 = some suffix5217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.r ([3431750783493437474] ++ tail) = some tail from by
      intro tail
      rfl) suffix5217
  | decide +kernel

theorem ok_root_10_5_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.l suffix5217 = some suffix5250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 3824531889755002946, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5250
  | decide +kernel

theorem ok_root_10_5_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.r suffix5250 = some suffix5251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.r ([3688456048085244218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5251
  | decide +kernel

theorem ok_root_10_5_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.l suffix5251 = some suffix5284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.l ([0, 1367, 2594080613012351634, 779, 779, 1367, 1648323841256409906, 779, 1367, 1367, 1367, 779, 1367, 1367, 1367, 1367, 1367, 2972383282334017618, 17, 779, 2693159796140583674, 1531229890503932002, 17, 1367, 1711374064190573530, 1367, 1367, 1367, 1367, 1367, 1367, 1367, 1367] ++ tail) = some tail from by
      intro tail
      rfl) suffix5284
  | decide +kernel

theorem ok_root_10_5_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.r suffix5284 = some suffix5285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.r ([2549044513802561690] ++ tail) = some tail from by
      intro tail
      rfl) suffix5285
  | decide +kernel

theorem ok_root_10_5_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.l suffix5285 = some suffix5318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5318
  | decide +kernel

theorem ok_root_10_5_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.r suffix5318 = some suffix5351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.r ([0, 779, 17, 779, 779, 779, 1837475076910165310, 779, 779, 779, 2657130930435496962, 779, 779, 779, 1846482293420248318, 779, 779, 779, 17, 779, 779, 779, 17, 779, 779, 779, 2639116497541180422, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5351
  | decide +kernel

theorem ok_root_10_5_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.l suffix5351 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.l ([3314656836590962778] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

theorem ok_root_10_5_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.r suffix5352 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

theorem ok_root_10_5_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.l suffix5352 = some suffix5353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.l ([3607390743553604050] ++ tail) = some tail from by
      intro tail
      rfl) suffix5353
  | decide +kernel

theorem ok_root_10_5_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.r suffix5353 = some suffix5354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5354
  | decide +kernel

theorem ok_root_10_5_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.l suffix5354 = some suffix5355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.l ([2639115939314165938] ++ tail) = some tail from by
      intro tail
      rfl) suffix5355
  | decide +kernel

theorem ok_root_10_5_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.r suffix5355 = some suffix5356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5356
  | decide +kernel

theorem ok_root_10_5_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.l suffix5356 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.l ([4607715053748250634] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_10_5_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.r suffix5357 = some suffix5358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.r ([2368899729625975794] ++ tail) = some tail from by
      intro tail
      rfl) suffix5358
  | decide +kernel

theorem ok_root_10_5_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.l suffix5358 = some suffix5368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.l ([0, 3895762831898843290, 17, 4022941202276947642, 17, 4247518909365753274, 17, 4193783473778988562, 3850744350526937314, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5368
  | decide +kernel

theorem ok_root_10_5_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.r suffix5368 = some suffix5369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5369
  | decide +kernel

theorem ok_root_10_5_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.l suffix5369 = some suffix5384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.l ([0, 17, 779, 779, 779, 779, 21, 3824470351463585882, 779, 779, 779, 779, 779, 3832861850295343410, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5384
  | decide +kernel

theorem ok_root_10_5_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.r suffix5384 = some suffix5385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.r ([3499304601587956146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5385
  | decide +kernel

theorem ok_root_10_5_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.l suffix5385 = some suffix5404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.l ([0, 17, 17, 4607588433440429198, 17, 4607363536647332618, 1765417208103963618, 3976686939616957382, 17, 4607698706394645326, 4269418784683209842, 1819970508662239838, 1828467834916219346, 1367, 1367, 4607777789317088378, 17, 1964436981635085418, 4201864214772782194] ++ tail) = some tail from by
      intro tail
      rfl) suffix5404
  | decide +kernel

theorem ok_root_10_5_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.r suffix5404 = some suffix5405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.r ([2558051506697783594] ++ tail) = some tail from by
      intro tail
      rfl) suffix5405
  | decide +kernel

theorem ok_root_10_5_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.l suffix5405 = some suffix5434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.l ([0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 17, 779, 1738395275315662006, 779, 4608142577955878294, 4607562096239531626, 779, 779, 4608067334738875538, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5434
  | decide +kernel

theorem ok_root_10_5_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.r suffix5434 = some suffix5463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.r ([0, 779, 17, 779, 779, 779, 17, 779, 779, 779, 17, 779, 779, 779, 17, 779, 779, 17, 779, 17, 779, 17, 17, 779, 779, 1882510832674442406, 17, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5463
  | decide +kernel

theorem ok_root_10_5_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.l T4_5.l T5_6.r suffix5160 = some suffix5463 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_10.r T3_10.l T4_5.l T5_6.r suffix5161 = some suffix5463
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
            · exact ok_root_10_5_6_b25_b0
            · exact ok_root_10_5_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5178)
            · exact ok_root_10_5_6_b25_b2
            · exact ok_root_10_5_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
            · exact ok_root_10_5_6_b25_b4
            · exact ok_root_10_5_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
            · exact ok_root_10_5_6_b25_b6
            · exact ok_root_10_5_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5216)
            · exact ok_root_10_5_6_b25_b8
            · exact ok_root_10_5_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5250)
            · exact ok_root_10_5_6_b25_b10
            · exact ok_root_10_5_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5284)
            · exact ok_root_10_5_6_b25_b12
            · exact ok_root_10_5_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5318)
            · exact ok_root_10_5_6_b25_b14
            · exact ok_root_10_5_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_10_5_6_b25_b16
            · exact ok_root_10_5_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
            · exact ok_root_10_5_6_b25_b18
            · exact ok_root_10_5_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5355)
            · exact ok_root_10_5_6_b25_b20
            · exact ok_root_10_5_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_10_5_6_b25_b22
            · exact ok_root_10_5_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5368)
            · exact ok_root_10_5_6_b25_b24
            · exact ok_root_10_5_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5384)
            · exact ok_root_10_5_6_b25_b26
            · exact ok_root_10_5_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_10_5_6_b25_b28
            · exact ok_root_10_5_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
            · exact ok_root_10_5_6_b25_b30
            · exact ok_root_10_5_6_b25_b31

theorem ok_root_10_5_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.l T4_5.r T5_6.l suffix5463 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.l T4_5.r T5_6.l ([0, 0, 779, 0, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 4475023896906569578, 3692948414127431990, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 3674625040229181466, 21, 0, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_10_5_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.l T4_5.r T5_6.r suffix5508 = some suffix5753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.l T4_5.r T5_6.r ([0, 0, 779, 779, 779, 779, 779, 779, 779, 779, 3440757505981070366, 4243754251288119754, 2440956937384758814, 2875099768606436998, 2549543988349923326, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 3697946791640046146, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 3617462209447205602, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 415, 779, 415, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 2810646397477703414, 2377906293292592702, 0, 779, 779, 779, 779, 779, 779, 3814556558197611354, 4176537259698297530, 3770188678060579902, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix5753
  | decide +kernel

theorem ok_root_10_5_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.r T4_5.l T5_6.l suffix5753 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.r T4_5.l T5_6.l ([0, 1884431503304160102, 1903061120902051586, 2164482384173142022, 1993990938367619670, 2299370139906207870, 2164832943212590086] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_10_5_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.r T4_5.l T5_6.r suffix5760 = some suffix5845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.r T4_5.l T5_6.r ([0, 1378370548496283826, 1397268180714953458, 1197962542978293190, 1397159385301513166, 1233992289294162306, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 1367, 1367, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 1367, 779, 779, 779, 0, 779, 779, 779, 779, 779128245851106902, 779, 779, 104937629711072278, 779, 779, 779, 1103387581995462206, 779, 779, 779, 887214623947607622, 779, 779, 1367, 4948042750713494, 779, 779, 916755210448140370, 393370144094550882, 1585272033682250106, 1631389390355389258, 1405128031104925118, 1703166480457135466, 1540236951959050762, 0, 779, 779, 779, 779, 779, 779, 779, 779, 998119388278159234, 1367, 779, 779, 1227512741221103450, 789405547911707370, 779, 779, 763166801977670122, 779, 1179947921097456862, 1200314861045577962, 726486922641234882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5845
  | decide +kernel

theorem ok_root_10_5_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.r T4_5.r T5_6.l suffix5845 = some suffix5857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.r T4_5.r T5_6.l ([0, 13, 0, 779, 779, 779, 779, 779, 779, 779, 13, 2137943192001492882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5857
  | decide +kernel

theorem ok_root_10_5_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.r T4_5.r T5_6.r suffix5857 = some suffix5970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.r T4_5.r T5_6.r ([0, 1686342981079079810, 1270793557177851574, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 1254753880541534618, 853273807123200954, 13, 13, 1459997517800472158, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 13, 3248784188561562566, 13, 1105378629090057178] ++ tail) = some tail from by
      intro tail
      rfl) suffix5970
  | decide +kernel

theorem ok_root_10_5_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_10.v).add T4_5.v).add T5_6.v) T1_8 T2_10 T3_10 T4_5 T5_6 suffix3896 = some suffix5970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_10 T4_5 T5_6 suffix3897 = some suffix5970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3913)
            · exact ok_root_10_5_6_b0
            · exact ok_root_10_5_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_10_5_6_b2
            · exact ok_root_10_5_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3923)
            · exact ok_root_10_5_6_b4
            · exact ok_root_10_5_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
            · exact ok_root_10_5_6_b6
            · exact ok_root_10_5_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
            · exact ok_root_10_5_6_b8
            · exact ok_root_10_5_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_10_5_6_b10
            · exact ok_root_10_5_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_10_5_6_b12
            · exact ok_root_10_5_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
            · exact ok_root_10_5_6_b14
            · exact ok_root_10_5_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_10_5_6_b16
            · exact ok_root_10_5_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5011)
            · exact ok_root_10_5_6_b18
            · exact ok_root_10_5_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_10_5_6_b20
            · exact ok_root_10_5_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
            · exact ok_root_10_5_6_b22
            · exact ok_root_10_5_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
            · exact ok_root_10_5_6_b24
            · exact ok_root_10_5_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5508)
            · exact ok_root_10_5_6_b26
            · exact ok_root_10_5_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
            · exact ok_root_10_5_6_b28
            · exact ok_root_10_5_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5857)
            · exact ok_root_10_5_6_b30
            · exact ok_root_10_5_6_b31

theorem ok_root_10_5_7 : run_root_10_5 T5_7 suffix5970 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_7 ([0, 0, 3450002693811083674, 3179549036974365018, 3377707502182578714, 2323864558228777490, 2395922040639212330, 0, 3405467864088451554, 3441074465943853738, 3405555635889117906, 2495001026366454950, 2693159083703647950, 0, 0, 869358357745037046, 0, 17, 3224584912854710882, 17, 2386914652238433122, 17, 17, 2377907298214136722, 0, 3413736131555162970, 3459176593274969050, 2422943191609453790, 2522021954023579414, 3233591914394164114, 3458771844189043958, 2386914188256267534, 2413935253503094606, 0, 1423143799666387802, 1233992142996319494, 17, 1441157622558149902, 0, 968278944852578190, 1113141293643223038, 1170940798966996878, 1261786357688176598, 699227830356672022] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_10_5_8 : run_root_10_5 T5_8 suffix6014 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_10_5_9 : run_root_10_5 T5_9 suffix6014 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_10_5_10 : run_root_10_5 T5_10 suffix6014 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_10_5_11 : run_root_10_5 T5_11 suffix6014 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix3888 = some suffix6014 := by
  have h12 : allH [] run_root_10_5 suffix6014 = some suffix6014 := rfl
  have h11 := prepend (f := run_root_10_5) ok_root_10_5_11 h12
  have h10 := prepend (f := run_root_10_5) ok_root_10_5_10 h11
  have h9 := prepend (f := run_root_10_5) ok_root_10_5_9 h10
  have h8 := prepend (f := run_root_10_5) ok_root_10_5_8 h9
  have h7 := prepend (f := run_root_10_5) ok_root_10_5_7 h8
  have h6 := prepend (f := run_root_10_5) ok_root_10_5_6 h7
  have h5 := prepend (f := run_root_10_5) ok_root_10_5_5 h6
  have h4 := prepend (f := run_root_10_5) ok_root_10_5_4 h5
  have h3 := prepend (f := run_root_10_5) ok_root_10_5_3 h4
  have h2 := prepend (f := run_root_10_5) ok_root_10_5_2 h3
  have h1 := prepend (f := run_root_10_5) ok_root_10_5_1 h2
  have h0 := prepend (f := run_root_10_5) ok_root_10_5_0 h1
  exact h0

theorem ok_root_10_6 : run_root_10 T4_6 suffix6014 = some suffix6039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 0, 4052567405900077298, 0, 5, 3547386476436134514, 3699780144760625522, 5, 3790927120696352086, 3199289702809083582, 2678546671492679994, 0, 13, 1695807577077992678, 3701030911900658434, 0, 3281751944142679414, 2965005176509571070, 13, 0, 13, 13, 0, 3626423483283546014, 2037399572578414590] ++ tail) = some tail from by
      intro tail
      rfl) suffix6039
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix6039 = some suffix6040 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6040
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix6040 = some suffix6040 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6040
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix6040 = some suffix6040 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6040
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix6040 = some suffix6040 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6040
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix6040 = some suffix6040 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6040
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3790 = some suffix6040 := by
  have h12 : allH [] run_root_10 suffix6040 = some suffix6040 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix6040 = some suffix6059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([5, 5, 0, 3163007656502808582, 2570095354921902078, 2866936993837411454, 0, 2569725824123871230, 2804300015754511842, 0, 1362066215978924298, 1749982713700489898, 0, 13, 0, 0, 2192562532099320370, 2624758562795661754, 2625112068474280314] ++ tail) = some tail from by
      intro tail
      rfl) suffix6059
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_10.v) T1_8 T2_10 L3 L4 L5 suffix0 = some suffix6059 := by
  have h12 : allH [] run_root suffix6059 = some suffix6059 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
