import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_5.v).add v.v) T1_11 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2497722548494540238, 2200599433966525950, 0, 0, 5, 0, 0, 1696321134670125362, 1443750961955739234, 2802860424343591666, 3038924281967810954, 3003896826828036498, 0, 0, 0, 3332671547674207346, 13, 13, 2533653029175561758] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_5.v).add T3_1.v).add v.v) T1_11 T2_5 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix19 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix20 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 2040127448040986190, 3327496027209393346, 0, 0, 5, 5, 5, 0, 2733390312428816050, 3183143344037829766, 4078581618774646382, 0, 1300693542850534018, 5, 2497494090627685790, 0, 2651525074407483522, 2885259255845481526, 13, 3308122631326689546, 2794879400051084294, 13, 0, 3172751120356278270, 3055551616436735870, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

noncomputable def run_root_1_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_1.v).add T4_2.v).add v.v) T1_11 T2_5 T3_1 T4_2 v

theorem ok_root_1_2_0 : run_root_1_2 T5_0 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_1 : run_root_1_2 T5_1 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_2 : run_root_1_2 T5_2 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_3 : run_root_1_2 T5_3 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_4 : run_root_1_2 T5_4 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_5 : run_root_1_2 T5_5 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_6 : run_root_1_2 T5_6 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_7 : run_root_1_2 T5_7 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_1_2_8 : run_root_1_2 T5_8 suffix47 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_8 ([0, 0, 720065517024449390, 1161927732616008086, 1382199485396619270, 981783219475198686, 1017689137614483462, 0, 1669893132110848006, 1, 1408816132220280838, 1642611852109856774, 0, 2408930585777569798, 2426452737884258310, 3408209303044849670, 3182726552151015430, 2472226331020697606, 2444572114286510086, 3353897500211438158, 3416948135693271046, 0, 2444155081120063494, 1, 1, 2444198675260522502, 1, 3209545753993953286, 1, 0, 837474225639575982, 0, 0, 2544080798984643086, 2498772793817186310, 3227524031635489898, 3362684797258179126, 3245371304478295098, 0, 2453266923482537990, 2416957097953812486, 3425717823382478854, 3200362624385384454, 3380488089640075814] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_1_2_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.l T4_2.l T5_9.l suffix92 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.l T4_2.l T5_9.l ([0, 1088696469336102546, 5, 3250409129306494466, 5, 0, 59, 59, 1539, 59, 59, 59, 59, 59, 943, 59, 943, 59, 59, 59, 59, 1539, 59, 1539, 0, 1539, 1539, 59, 1539, 943, 943, 59, 943, 59, 943, 1539, 1539, 1454231008890065350, 5, 5, 845466776362817426, 1209642593537759714, 0, 943, 943, 943, 59, 943, 943, 943, 943, 943, 943, 943, 943, 0, 943, 943, 943, 943, 0, 943, 943, 943, 943, 59, 59, 59, 59, 943, 943, 943, 943, 943, 943, 943, 943, 943, 59, 943, 59, 59, 943, 943, 943, 943, 0, 943, 943, 943, 943, 943, 59, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 1238128235003253406, 1615493836342040314] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_1_2_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.l T4_2.l T5_9.r suffix205 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.l T4_2.l T5_9.r ([0, 2136592682590411474, 5, 1974269315838385246, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_1_2_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.l T4_2.r T5_9.l suffix210 = some suffix295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.l T4_2.r T5_9.l ([0, 962560856393167970, 1335594364952491930, 3033037000271040594, 0, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 59, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1849417434911899654, 2055633743851381334, 1643003901060542470, 1723572385002558038, 1930315721062772742, 548238486981883250, 1015750830646630602, 0, 188843148871471782, 943, 17908845204476166, 1539, 59, 59, 59, 59, 1089641083837476870, 943, 1238066262879354886, 1539, 943, 943, 943, 59, 59, 936421999705534470, 943, 943, 943, 943, 0, 943, 943, 1539, 1539, 59, 943, 943, 943, 943, 943, 943, 1539, 1539, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 1543190218437664774, 2567574549542564638, 1363956491774177286, 1489323305553892262, 1615046224133066758] ++ tail) = some tail from by
      intro tail
      rfl) suffix295
  | decide +kernel

theorem ok_root_1_2_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.l T4_2.r T5_9.r suffix295 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.l T4_2.r T5_9.r ([0, 2298106843379505458, 2477797829759870778, 3832857147889162286, 2324235637971060946, 1947529442712623242, 2109070009044653578] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_1_2_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.r T4_2.l T5_9.l suffix302 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.r T4_2.l T5_9.l ([0, 0, 59, 59, 59, 59, 59, 5, 59, 59, 59, 59, 0, 59, 943, 59, 1539, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 0, 59, 59, 1539, 59, 59, 59, 1539, 59, 943, 59, 59, 59, 59, 59, 59, 1539, 59, 1539, 59, 59, 1539, 3754761847168639454, 0, 59, 3673468931108929542, 0, 59, 59, 59, 59, 59, 59, 2408658490900193286, 2796047627568205830, 0, 943, 943, 59, 59, 2931311381978816518, 3165225702998507958, 59, 59, 943, 2805219689119465478, 943, 943, 59, 943, 2985240047875883182, 943, 59, 59, 943, 2688082169949470726, 943, 0, 943, 943, 943, 943, 943, 59, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 943, 943, 59, 59, 59, 59, 59, 59, 0, 59, 943, 59, 59, 59, 59, 59, 59, 943, 943, 59, 943, 59, 943, 59, 59, 59, 943, 59, 943, 59, 943, 59, 59, 943, 943, 943, 943, 943, 943, 59, 943, 3461667231542019210, 0, 59, 3906705557095347874, 3708837444862735682, 3564880586578474426, 3744646339304355690, 943, 943, 3672808647885649274, 1467, 943, 943, 3700331623782298046, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 1539, 59, 59, 59, 59, 59, 59, 59, 59, 943, 59, 59, 59, 943, 59, 59, 3591981349356205098, 3699795061269460306, 59, 59, 2445451212863992230, 2787408107754493490, 2426839345523015686, 4245145472798299354, 3435125219015770118, 0, 1539, 1539, 943, 943, 943, 943, 3502182035944116894, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_1_2_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.r T4_2.l T5_9.r suffix548 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.r T4_2.l T5_9.r ([0, 0, 1539, 1539, 21, 3708126442752884734, 0, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 3670440913078071142, 0, 943, 0, 943, 943, 943, 943, 1467, 943, 943, 943, 0, 943, 943, 0, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_1_2_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l suffix595 = some suffix624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 1539, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix624
  | decide +kernel

theorem ok_root_1_2_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r suffix624 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r ([0, 59, 1539, 59, 1539, 59, 59, 59, 1539, 1539, 1539, 59, 1539, 59, 59, 59, 1539, 59, 59, 59, 59, 59, 1539, 1539, 1539, 59, 59, 59, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_1_2_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l suffix653 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l ([2623797997999415302] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_1_2_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r suffix654 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r ([4360578585134010374] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_1_2_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l suffix655 = some suffix656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l ([3398450978132656134] ++ tail) = some tail from by
      intro tail
      rfl) suffix656
  | decide +kernel

theorem ok_root_1_2_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r suffix656 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_1_2_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l suffix671 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_1_2_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r suffix672 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r ([3807416921959297030] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_1_2_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l suffix673 = some suffix674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l ([2444216859962925062] ++ tail) = some tail from by
      intro tail
      rfl) suffix674
  | decide +kernel

theorem ok_root_1_2_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r suffix674 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r ([4609445380105884134] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_1_2_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l suffix675 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_1_2_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r suffix676 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r ([2713729553756233734] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_1_2_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l suffix677 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_1_2_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r suffix678 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r ([3474968328788393990] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_1_2_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l suffix679 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_1_2_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r suffix679 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r ([3245047751455154182] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_1_2_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l suffix680 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 1940345376089104390, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_1_2_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r suffix713 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.l T5_9.l.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 943, 59, 943, 59, 59, 59, 59, 59, 59, 59, 943, 59, 59, 59, 59, 59, 943, 943, 943, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_1_2_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l suffix746 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.l ([0, 59, 59, 1, 1539, 59, 59, 1539, 1, 1539, 59, 1976198337121878022, 59, 1975947914708410374, 59, 59, 679, 2777332616534728710, 1539, 1, 59, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_1_2_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r suffix768 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.l T4_2.r.r T5_9.l.r ([0, 59, 1539, 1539, 1539, 59, 59, 1539, 1539, 1539, 1539, 1539, 1539, 59, 1539, 1539, 1539, 943, 943, 1539, 1539, 59, 59, 1539, 1539, 1539, 943, 1539, 1539, 59, 943, 1539, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_1_2_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l suffix801 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.l ([3655111433633476614] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_1_2_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r suffix802 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.l T5_9.l.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_1_2_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l suffix835 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.l ([3380199050902953990] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_1_2_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r suffix836 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.l T3_1.r.r T4_2.r.r T5_9.l.r ([0, 59, 59, 59, 1539, 59, 59, 59, 1539, 59, 59, 1539, 1539, 59, 59, 1539, 1539, 59, 59, 59, 1539, 59, 59, 59, 59, 59, 59, 1539, 1539, 59, 59, 59, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_1_2_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l suffix869 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.l ([2435279617374666758] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_1_2_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r suffix870 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.l T5_9.l.r ([4316455940795912646] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_1_2_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l suffix871 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.l ([2452960013277290502] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_1_2_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.l T4_2.r.r T5_9.l.r ([3698847675220844670] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_1_2_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.l ([3173578632705245190] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_1_2_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r suffix874 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.l T5_9.l.r ([0, 59, 1539, 59, 1539, 1539, 59, 943, 59, 943, 59, 1539, 59, 59, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_1_2_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l suffix889 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_1_2_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_5.l.r T3_1.r.r T4_2.r.r T5_9.l.r ([3425120852594491398] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_1_2_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.l T3_1.r T4_2.r T5_9.l suffix594 = some suffix891 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_5.l T3_1.r T4_2.r T5_9.l suffix595 = some suffix891
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
            · exact ok_root_1_2_9_b6_b0
            · exact ok_root_1_2_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
            · exact ok_root_1_2_9_b6_b2
            · exact ok_root_1_2_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_1_2_9_b6_b4
            · exact ok_root_1_2_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
            · exact ok_root_1_2_9_b6_b6
            · exact ok_root_1_2_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_1_2_9_b6_b8
            · exact ok_root_1_2_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
            · exact ok_root_1_2_9_b6_b10
            · exact ok_root_1_2_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
            · exact ok_root_1_2_9_b6_b12
            · exact ok_root_1_2_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
            · exact ok_root_1_2_9_b6_b14
            · exact ok_root_1_2_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_1_2_9_b6_b16
            · exact ok_root_1_2_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix768)
            · exact ok_root_1_2_9_b6_b18
            · exact ok_root_1_2_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
            · exact ok_root_1_2_9_b6_b20
            · exact ok_root_1_2_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
            · exact ok_root_1_2_9_b6_b22
            · exact ok_root_1_2_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
            · exact ok_root_1_2_9_b6_b24
            · exact ok_root_1_2_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_1_2_9_b6_b26
            · exact ok_root_1_2_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_1_2_9_b6_b28
            · exact ok_root_1_2_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_1_2_9_b6_b30
            · exact ok_root_1_2_9_b6_b31

theorem ok_root_1_2_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.r T4_2.r T5_9.r suffix891 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.l T3_1.r T4_2.r T5_9.r ([0, 0, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 3805549851985626110, 0, 4607593303040897686, 3933168595735171078, 3441967823098413062, 4041190995473186822, 0, 943, 943, 943, 1539, 943, 1539, 1539, 1539, 943, 1539, 943, 1539, 1539, 1539, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 3413735854930029570, 0, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 943, 1539, 1539, 943, 1539, 1539, 1539, 943, 1539, 1539, 943, 1539, 1539, 1539, 3287635134284818970, 0, 59, 59, 59, 1539, 1539, 59, 943, 59, 943, 59, 59, 1539, 943, 943, 943, 943, 943, 59, 4318957936630151770, 0, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 59, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 1539, 3976684846279899338, 0, 1539, 1539, 1539, 1539, 943, 943, 943, 943, 943, 943, 1539, 3643419835893783402, 3761032611772571654, 3422743445689403506, 0, 1539, 943, 943, 943, 1539, 1539, 21, 4536194712544391174, 4354987077984663130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_1_2_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.l T4_2.l T5_9.l suffix1036 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.l T4_2.l T5_9.l ([2372142180333524562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_1_2_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.l T4_2.l T5_9.r suffix1037 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_1_2_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.l T4_2.r T5_9.l suffix1037 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.l T4_2.r T5_9.l ([2525256558309298182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_2_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.l T4_2.r T5_9.r suffix1038 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.l T4_2.r T5_9.r ([2893399129839375834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_1_2_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.r T4_2.l T5_9.l suffix1039 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.r T4_2.l T5_9.l ([3944534458803163246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_1_2_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.r T4_2.l T5_9.r suffix1040 = some suffix1041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.r T4_2.l T5_9.r ([3727143837718550450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1041
  | decide +kernel

theorem ok_root_1_2_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.r T4_2.r T5_9.l suffix1041 = some suffix1042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_5.r T3_1.r T4_2.r T5_9.l ([4056135086629371910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1042
  | decide +kernel

theorem ok_root_1_2_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.r T4_2.r T5_9.r suffix1042 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_5.r T3_1.r T4_2.r T5_9.r ([0, 3002224019731648958, 2947477282422587398, 4231413813534572550, 3618511951416172550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_1_2_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.l T4_2.l T5_9.l suffix1047 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.l T4_2.l T5_9.l ([0, 1015908498820569834, 0, 943, 943, 943, 943, 943, 943, 2681837936349027074, 0, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 0, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 1453311091160389706, 944926455840643730, 1380821629445086622, 719606192594475002, 0, 943, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_1_2_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.l T4_2.l T5_9.r suffix1102 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.l T4_2.l T5_9.r ([0, 5, 1802921063231790622, 5, 1758341488955105214, 1676573498014744574, 1713525670220405990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_1_2_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.l T4_2.r T5_9.l suffix1109 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_5.l T3_1.l T4_2.r T5_9.l ([0, 0, 943, 943, 943, 943, 943, 0, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 1079328176197623814, 1307314927040345266, 1246022960536360258, 1254626063884513598, 816729357505649426, 1068223272057866106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_1_2_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.l T4_2.r T5_9.r suffix1141 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_5.l T3_1.l T4_2.r T5_9.r ([0, 1801650955771461182, 2422944783544442534, 2134714743079987874, 1758175622032529978, 1847417028357806018, 1684354291101655030, 17, 1595781723440815158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_1_2_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.l suffix1151 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.l ([0, 235, 943, 235, 943, 235, 943, 235, 235, 943, 943, 943, 235, 235, 235, 235, 235, 235, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_1_2_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.r suffix1171 = some suffix1196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.l T5_9.l.r ([0, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1196
  | decide +kernel

theorem ok_root_1_2_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.l suffix1196 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.l ([0, 235, 943, 59, 59, 59, 59, 59, 59, 943, 943, 943, 943, 943, 943, 943, 59, 235, 235, 235, 943, 235, 235, 235, 235, 943, 943, 943, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_1_2_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.r suffix1227 = some suffix1260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.l T4_2.l.r T5_9.l.r ([0, 943, 943, 943, 943, 943, 943, 59, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 235, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1260
  | decide +kernel

theorem ok_root_1_2_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.l suffix1260 = some suffix1261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.l ([3290328135553984018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1261
  | decide +kernel

theorem ok_root_1_2_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.r suffix1261 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.l T5_9.l.r ([0, 943, 943, 943, 943, 13, 3645778254070289842, 943, 943, 943, 13, 13, 943, 943, 235, 943, 13, 13, 943, 943, 943, 943, 13, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_1_2_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.l suffix1285 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.l ([0, 59, 59, 59, 59, 235, 59, 59, 59, 3273013026909806822, 943, 59, 59, 3484088472572162934, 3475309972012782038, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 943, 943, 943, 13, 13, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_1_2_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.r suffix1316 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.l T3_1.r.r T4_2.l.r T5_9.l.r ([0, 59, 943, 59, 59, 943, 943, 59, 59, 943, 943, 59, 943, 943, 943, 59, 943, 235, 943, 235, 943, 235, 943, 235, 943, 943, 943, 943, 943, 943, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_1_2_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.l suffix1349 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_1_2_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.r suffix1349 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.l T5_9.l.r ([2777968912192092314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_1_2_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.l suffix1350 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.l ([2490143818257072134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_1_2_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.r suffix1351 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_5.l.r T3_1.r.l T4_2.l.r T5_9.l.r ([0, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_1_2_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.l.l T5_9.l.l suffix1367 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_5.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_5.l.r T3_1.r.r T4_2.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_05
