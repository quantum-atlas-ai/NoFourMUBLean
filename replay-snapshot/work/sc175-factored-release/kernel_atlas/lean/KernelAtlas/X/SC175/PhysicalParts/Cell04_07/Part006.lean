import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_07.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_4.r suffix6922 = some suffix6922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6922
  | decide +kernel

theorem ok_root_8_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_8.l T5_4.l suffix6922 = some suffix6923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_8.l T5_4.l ([3434559933901697198] ++ tail) = some tail from by
      intro tail
      rfl) suffix6923
  | decide +kernel

theorem ok_root_8_8_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.l suffix6924 = some suffix6925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.l ([3244960166373749094] ++ tail) = some tail from by
      intro tail
      rfl) suffix6925
  | decide +kernel

theorem ok_root_8_8_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.r suffix6925 = some suffix6958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.r ([0, 3298783665785401606, 443, 5, 443, 1319, 443, 443, 443, 3807039916446052454, 4139686490680586358, 5, 3671668431054172574, 1319, 1319, 3564381711888281614, 443, 2623569365672391462, 443, 5, 443, 1319, 443, 1319, 443, 3145336449516171926, 367, 2893284506842665822, 2847932070263329906, 1319, 367, 2992706205576589806, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix6958
  | decide +kernel

theorem ok_root_8_8_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.l suffix6958 = some suffix6959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6959
  | decide +kernel

theorem ok_root_8_8_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.r suffix6959 = some suffix6960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.r ([2803370414800106326] ++ tail) = some tail from by
      intro tail
      rfl) suffix6960
  | decide +kernel

theorem ok_root_8_8_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.l suffix6960 = some suffix6961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.l ([3353441626578751494] ++ tail) = some tail from by
      intro tail
      rfl) suffix6961
  | decide +kernel

theorem ok_root_8_8_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.r suffix6961 = some suffix6994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.r ([0, 1319, 443, 1319, 443, 1319, 443, 1227, 443, 1319, 1319, 1319, 443, 1319, 1319, 1227, 1227, 1319, 443, 1319, 443, 1319, 443, 1227, 443, 1319, 367, 1319, 443, 1319, 1319, 1227, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6994
  | decide +kernel

theorem ok_root_8_8_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.l suffix6994 = some suffix6995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.l ([3164317328150089734] ++ tail) = some tail from by
      intro tail
      rfl) suffix6995
  | decide +kernel

theorem ok_root_8_8_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.r suffix6995 = some suffix6996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.r ([3011027789387133134] ++ tail) = some tail from by
      intro tail
      rfl) suffix6996
  | decide +kernel

theorem ok_root_8_8_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.l suffix6996 = some suffix6997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.l ([3879185376841035902] ++ tail) = some tail from by
      intro tail
      rfl) suffix6997
  | decide +kernel

theorem ok_root_8_8_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.r suffix6997 = some suffix7028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.r ([0, 4346685080932896774, 4580168909306007886, 3995668295549186270, 4400183510946541838, 4023150817320767494, 367, 3906110252235223046, 4211805537378865158, 4607278442230689998, 17, 4382827819847651334, 4607383545125679398, 4256788843002081286, 4607339894782120062, 3770479723952468478, 367, 3315998705693070158, 3378543668724634762, 367, 367, 3460474040022462822, 3653566273318547926, 4400025438802268630, 367, 3743159359630979918, 3859593621040125162, 4373715483421945862, 367, 3995659602443104478, 4391018231041479070] ++ tail) = some tail from by
      intro tail
      rfl) suffix7028
  | decide +kernel

theorem ok_root_8_8_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.l suffix7028 = some suffix7028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7028
  | decide +kernel

theorem ok_root_8_8_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.r suffix7028 = some suffix7029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.r ([3545396327892382406] ++ tail) = some tail from by
      intro tail
      rfl) suffix7029
  | decide +kernel

theorem ok_root_8_8_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.l suffix7029 = some suffix7030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.l ([3645639495941427206] ++ tail) = some tail from by
      intro tail
      rfl) suffix7030
  | decide +kernel

theorem ok_root_8_8_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.r suffix7030 = some suffix7063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.r ([0, 1319, 1319, 3726405522559741958, 1319, 1319, 1319, 1319, 1227, 4095225763496030214, 4463962553024958470, 3996164386849337350, 4310902004172402694, 3906496345236828166, 1319, 3825431766390689798, 4041279179096125446, 1319, 367, 1319, 1319, 1319, 367, 1319, 1227, 4032219503419510790, 367, 3897155812375490566, 4283766486045855750, 1319, 367, 3726475814061568006, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7063
  | decide +kernel

theorem ok_root_8_8_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.l suffix7063 = some suffix7064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.l ([3483536743754158086] ++ tail) = some tail from by
      intro tail
      rfl) suffix7064
  | decide +kernel

theorem ok_root_8_8_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.r suffix7064 = some suffix7065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.r ([3636175543537160198] ++ tail) = some tail from by
      intro tail
      rfl) suffix7065
  | decide +kernel

theorem ok_root_8_8_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.l suffix7065 = some suffix7066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.l ([2119570784400626986] ++ tail) = some tail from by
      intro tail
      rfl) suffix7066
  | decide +kernel

theorem ok_root_8_8_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.r suffix7066 = some suffix7099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.r ([0, 1777244676680414714, 1535, 5, 443, 1319, 367, 5, 443, 2254037251136361914, 367, 2155037224171312682, 1992714308222883706, 367, 367, 2227446344102958146, 1319, 1034388344344639698, 629029356717693642, 1191917625818921106, 908155776591477218, 845812840232007538, 1319, 1052701569498961818, 656406887012014402, 571, 367, 1533813180247390298, 1299511809328421314, 571, 367, 1462080792543450954, 1133239026706659586] ++ tail) = some tail from by
      intro tail
      rfl) suffix7099
  | decide +kernel

theorem ok_root_8_8_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.l suffix7099 = some suffix7100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.l ([1948355108600952362] ++ tail) = some tail from by
      intro tail
      rfl) suffix7100
  | decide +kernel

theorem ok_root_8_8_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.r suffix7100 = some suffix7101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.r ([1578936922703198138] ++ tail) = some tail from by
      intro tail
      rfl) suffix7101
  | decide +kernel

theorem ok_root_8_8_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.l suffix7101 = some suffix7102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.l ([2453293626822750774] ++ tail) = some tail from by
      intro tail
      rfl) suffix7102
  | decide +kernel

theorem ok_root_8_8_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.r suffix7102 = some suffix7135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.r ([0, 1319, 443, 1319, 443, 1319, 1319, 1319, 443, 1319, 367, 1319, 1319, 1319, 367, 1319, 1227, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 571, 367, 1319, 1319, 1319, 367, 1319, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix7135
  | decide +kernel

theorem ok_root_8_8_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.l suffix7135 = some suffix7136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.l ([2092927178411864934] ++ tail) = some tail from by
      intro tail
      rfl) suffix7136
  | decide +kernel

theorem ok_root_8_8_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.r suffix7136 = some suffix7165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.r ([0, 5, 443, 443, 1227, 443, 443, 2263738697746740078, 443, 5, 5, 1227, 1227, 1227, 1227, 5, 443, 5, 5, 1319, 1227, 1498382053697967650, 1319, 5, 1336103113919641466, 1319, 1227, 5, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7165
  | decide +kernel

theorem ok_root_8_8_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.l suffix7165 = some suffix7166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.l ([2767350697014596762] ++ tail) = some tail from by
      intro tail
      rfl) suffix7166
  | decide +kernel

theorem ok_root_8_8_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.r suffix7166 = some suffix7199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.r ([0, 367, 367, 2523831295486187026, 2433425326281586570, 367, 367, 2668218917632971802, 2532759372853499330, 3252442965057385858, 367, 2901579810972505618, 2901065634667378610, 367, 367, 3108938727489762310, 3090357419066652122, 571, 367, 1875673554598729786, 1686302699851598274, 367, 367, 1857931641699653402, 1587513598730754290, 571, 367, 2208491558208149546, 2091055238095923674, 367, 367, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix7199
  | decide +kernel

theorem ok_root_8_8_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.l suffix7199 = some suffix7200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.l ([2416228367423002066] ++ tail) = some tail from by
      intro tail
      rfl) suffix7200
  | decide +kernel

theorem ok_root_8_8_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.r suffix7200 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.r ([2163666419059095458] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_8_8_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.l suffix7201 = some suffix7202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.l ([3074175172689785094] ++ tail) = some tail from by
      intro tail
      rfl) suffix7202
  | decide +kernel

theorem ok_root_8_8_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.r suffix7202 = some suffix7235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.r ([0, 367, 367, 1319, 1319, 1127, 367, 1319, 1319, 367, 367, 3343477266779730326, 1319, 1127, 367, 1319, 1319, 367, 367, 1885348720052909378, 1319, 571, 367, 1319, 1319, 367, 367, 571, 367, 571, 367, 2560712510680330926, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix7235
  | decide +kernel

theorem ok_root_8_8_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.l suffix7235 = some suffix7236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.l ([2623824606762365574] ++ tail) = some tail from by
      intro tail
      rfl) suffix7236
  | decide +kernel

theorem ok_root_8_8_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.r suffix7236 = some suffix7269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.r ([0, 2641584004490326782, 1319, 5, 2389224370435044530, 1319, 1227, 1227, 1227, 3055361407064191646, 2982917094170686474, 2839302974159516590, 2757956929228264642, 3172815049290936606, 1319, 2983681680180507118, 1227, 1867246472282166770, 1587909126564321146, 1885208145773016650, 1668947531577882474, 1939681886129353754, 1319, 1903530149840557266, 1227, 2218070116962727378, 2001660098035111810, 2173069296471086650, 1992749578494203762, 2335506441370039230, 1319, 2236374576088757434, 2002038055157437986] ++ tail) = some tail from by
      intro tail
      rfl) suffix7269
  | decide +kernel

theorem ok_root_8_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.r T4_8.l T5_4.r suffix6923 = some suffix7269 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.r T4_8.l T5_4.r suffix6924 = some suffix7269
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_8_8_4_b29_b0
            · exact ok_root_8_8_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_8_8_4_b29_b2
            · exact ok_root_8_8_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
            · exact ok_root_8_8_4_b29_b4
            · exact ok_root_8_8_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
            · exact ok_root_8_8_4_b29_b6
            · exact ok_root_8_8_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
            · exact ok_root_8_8_4_b29_b8
            · exact ok_root_8_8_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7028)
            · exact ok_root_8_8_4_b29_b10
            · exact ok_root_8_8_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_8_8_4_b29_b12
            · exact ok_root_8_8_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7064)
            · exact ok_root_8_8_4_b29_b14
            · exact ok_root_8_8_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
            · exact ok_root_8_8_4_b29_b16
            · exact ok_root_8_8_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
            · exact ok_root_8_8_4_b29_b18
            · exact ok_root_8_8_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7102)
            · exact ok_root_8_8_4_b29_b20
            · exact ok_root_8_8_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
            · exact ok_root_8_8_4_b29_b22
            · exact ok_root_8_8_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7166)
            · exact ok_root_8_8_4_b29_b24
            · exact ok_root_8_8_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_8_8_4_b29_b26
            · exact ok_root_8_8_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_8_8_4_b29_b28
            · exact ok_root_8_8_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7236)
            · exact ok_root_8_8_4_b29_b30
            · exact ok_root_8_8_4_b29_b31

theorem ok_root_8_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_4.l suffix7269 = some suffix7269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7269
  | decide +kernel

theorem ok_root_8_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_4.r suffix7269 = some suffix7274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_4.r ([0, 5, 3316552263123595478, 1480350140311983482, 2056125218266207594] ++ tail) = some tail from by
      intro tail
      rfl) suffix7274
  | decide +kernel

theorem ok_root_8_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_8.v).add T5_4.v) T1_4 T2_7 T3_8 T4_8 T5_4 suffix6726 = some suffix7274 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_8 T5_4 suffix6727 = some suffix7274
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6728)
            · exact ok_root_8_8_4_b0
            · exact ok_root_8_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
            · exact ok_root_8_8_4_b2
            · exact ok_root_8_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
            · exact ok_root_8_8_4_b4
            · exact ok_root_8_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
            · exact ok_root_8_8_4_b6
            · exact ok_root_8_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
            · exact ok_root_8_8_4_b8
            · exact ok_root_8_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
            · exact ok_root_8_8_4_b10
            · exact ok_root_8_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
            · exact ok_root_8_8_4_b12
            · exact ok_root_8_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
            · exact ok_root_8_8_4_b14
            · exact ok_root_8_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
            · exact ok_root_8_8_4_b16
            · exact ok_root_8_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6790)
            · exact ok_root_8_8_4_b18
            · exact ok_root_8_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6792)
            · exact ok_root_8_8_4_b20
            · exact ok_root_8_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
            · exact ok_root_8_8_4_b22
            · exact ok_root_8_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6909)
            · exact ok_root_8_8_4_b24
            · exact ok_root_8_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
            · exact ok_root_8_8_4_b26
            · exact ok_root_8_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6923)
            · exact ok_root_8_8_4_b28
            · exact ok_root_8_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
            · exact ok_root_8_8_4_b30
            · exact ok_root_8_8_4_b31

theorem ok_root_8_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_5.l suffix7275 = some suffix7295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_5.l ([0, 5, 17, 5, 5, 5, 5, 17, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 1625805910582274534, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7295
  | decide +kernel

theorem ok_root_8_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_5.r suffix7295 = some suffix7296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_5.r ([1288035818484337310] ++ tail) = some tail from by
      intro tail
      rfl) suffix7296
  | decide +kernel

theorem ok_root_8_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_5.l suffix7296 = some suffix7297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_5.l ([1252738148698420834] ++ tail) = some tail from by
      intro tail
      rfl) suffix7297
  | decide +kernel

theorem ok_root_8_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_5.r suffix7297 = some suffix7297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7297
  | decide +kernel

theorem ok_root_8_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_5.l suffix7297 = some suffix7419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_5.l ([0, 5, 5, 3452484599903137798, 3870282383630331910, 4193965181098733574, 5, 3699672929990610950, 3924553535294328838, 3555522948057649158, 3699338880235548678, 0, 443, 443, 443, 443, 443, 443, 443, 1090901243892594826, 5, 5, 2948643901939822822, 2642223205677781854, 5, 5, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 5, 1261458582457546586, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 0, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix7419
  | decide +kernel

theorem ok_root_8_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_5.r suffix7419 = some suffix7423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_5.r ([0, 3940733347537352010, 1486901262509258914, 950639003210401706] ++ tail) = some tail from by
      intro tail
      rfl) suffix7423
  | decide +kernel

theorem ok_root_8_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_5.l suffix7423 = some suffix7426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_5.l ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7426
  | decide +kernel

theorem ok_root_8_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_5.r suffix7426 = some suffix7427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_5.r ([869737619817232070] ++ tail) = some tail from by
      intro tail
      rfl) suffix7427
  | decide +kernel

theorem ok_root_8_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_5.l suffix7427 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_5.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_8_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_5.r suffix7429 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_8_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_5.l suffix7429 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_8_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_5.r suffix7429 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_8_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_5.l suffix7429 = some suffix7571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_5.l ([0, 17, 3978316024368123910, 4401025331695407110, 3825185175624937478, 17, 4337843648024645638, 0, 443, 443, 443, 443, 443, 17, 17, 17, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 443, 443, 3860594611542028550, 17, 0, 443, 443, 443, 443, 3744761913292312582, 443, 443, 443, 4059345950914801670, 17, 3960293336085237766, 443, 3915573492806963206, 4140498336189734918, 3825501688994983942, 4023413765015998470, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 1319, 443, 443, 443, 0, 443, 443, 443, 443, 17, 443, 4473412796551995398, 17, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 3753453062605639686, 3915336358754037766, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 4246901726426981310, 17, 17, 4598806204501774342, 4409030755752092714, 4256691357029388294, 4300944707735421654] ++ tail) = some tail from by
      intro tail
      rfl) suffix7571
  | decide +kernel

theorem ok_root_8_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_5.r suffix7571 = some suffix7577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_5.r ([0, 17, 2035782341882509450, 4318958059057423062, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7577
  | decide +kernel

theorem ok_root_8_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_5.l suffix7577 = some suffix7582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_5.l ([0, 3519151867269320710, 1288115851425215618, 4004648390577770502, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7582
  | decide +kernel

theorem ok_root_8_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_5.r suffix7582 = some suffix7584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_5.r ([0, 4156829012821110926] ++ tail) = some tail from by
      intro tail
      rfl) suffix7584
  | decide +kernel

theorem ok_root_8_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_5.l suffix7584 = some suffix7632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_5.l ([0, 5, 929242994123471426, 572987796797520998, 5, 2001088029866269234, 1721244990404074758, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 5, 1479039668480596346, 7923218647481430, 7707594763079006, 1033482668885404854, 412548582499122446, 6987130692194286, 835922157614004930, 169310402544672062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7632
  | decide +kernel

theorem ok_root_8_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_5.r suffix7632 = some suffix7633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_5.r ([112842687345602558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7633
  | decide +kernel

theorem ok_root_8_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_5.l suffix7633 = some suffix7634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_5.l ([523577401314113798] ++ tail) = some tail from by
      intro tail
      rfl) suffix7634
  | decide +kernel

theorem ok_root_8_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_5.r suffix7634 = some suffix7634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7634
  | decide +kernel

theorem ok_root_8_8_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.l suffix7635 = some suffix7636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.l ([781133843485685990] ++ tail) = some tail from by
      intro tail
      rfl) suffix7636
  | decide +kernel

theorem ok_root_8_8_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.r suffix7636 = some suffix7637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.r ([386733618925402466] ++ tail) = some tail from by
      intro tail
      rfl) suffix7637
  | decide +kernel

theorem ok_root_8_8_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.l suffix7637 = some suffix7638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7638
  | decide +kernel

theorem ok_root_8_8_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.r suffix7638 = some suffix7639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7639
  | decide +kernel

theorem ok_root_8_8_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.l suffix7639 = some suffix7640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.l ([1751262544950703242] ++ tail) = some tail from by
      intro tail
      rfl) suffix7640
  | decide +kernel

theorem ok_root_8_8_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.r suffix7640 = some suffix7641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.r ([1381817842293446458] ++ tail) = some tail from by
      intro tail
      rfl) suffix7641
  | decide +kernel

theorem ok_root_8_8_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.l suffix7641 = some suffix7642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7642
  | decide +kernel

theorem ok_root_8_8_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.r suffix7642 = some suffix7643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.r ([756222294195435026] ++ tail) = some tail from by
      intro tail
      rfl) suffix7643
  | decide +kernel

theorem ok_root_8_8_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.l suffix7643 = some suffix7676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.l ([0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix7676
  | decide +kernel

theorem ok_root_8_8_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.r suffix7676 = some suffix7705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.r ([0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix7705
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
