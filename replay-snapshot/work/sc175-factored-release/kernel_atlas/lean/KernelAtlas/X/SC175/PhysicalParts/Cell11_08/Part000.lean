import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_8.v).add v.v) T1_11 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 1759838735879679718, 1417296883211825110, 0, 2479776959356234830, 3317261772353219346, 4330043923215043058, 21, 4043323099194204166, 2998575204891288014, 0, 475790197806123826, 7004253551200898, 4611154841082302982, 0, 0, 673799022059465298, 6889869823167018, 7786271327710662, 7452234515894006] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix20 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 1034794946795106302, 1318742011663257598, 0, 2497940891471547998, 2633286374568984430, 2885048149235772710, 2389889684661038750, 2579278448859222014, 2957044170446507334, 0, 13, 2435154378641206478, 2237013587441183774, 13, 2435154379319570054, 13, 2092722478024207918, 13, 2201090343705251614, 1885904340655074838, 2722980135176088758, 2542915314952219694, 0, 0, 0, 13, 4347086354247035138, 3798469633654966658, 3951266566394612002, 3869903393552513482, 21, 4608459427817627862, 9, 3490295994336061162, 9, 2954368480056829330, 3539016165850365958, 1786794363966555922, 7363827887368530, 0, 0, 9, 2531339168890492906, 0, 0, 7328583536724266, 7171284444219602, 0, 214504251740256474, 1159293380308507106, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add v.v) T1_11 T2_8 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix73 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([2904660457866764270, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix75 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 0, 2894275250707000518, 2507761942887788542, 0, 1715251339956170150, 0, 2894020163590524158, 13, 0, 2624120845699820290, 13, 2786452742256839330, 3092222527995808170, 13, 3381143396391833046, 0, 0, 2489285535812798994, 2922479923033793906] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix95 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 0, 3020024196536191970, 13, 3101361668620462650, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix101 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 3325785187259558098, 3636181718606580010] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix104 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([3734527355824161750, 3571817660890916210] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix106 = some suffix108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([3251843318651215878, 3062454811160716110] ++ tail) = some tail from by
      intro tail
      rfl) suffix108
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix108 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([7982591394469842, 0, 9, 2254923148260737478, 0, 0, 9, 2963868622143829250, 2821462659254288558, 3598691056513695918, 9, 17, 1902201540351591350, 2774225187021440074, 2658770758211698694, 3341678452081688822, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_8 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix125 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix126 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix127 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_7 ([8379171209982678] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix128 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_8 ([7609538730653794] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix129 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_9 ([0, 512316468002367082, 1372731763241395150, 8633451048322730, 1282466084848592434, 584514391507682206] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_10.l suffix136 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_10.l ([0, 9, 21, 9, 9, 21, 0, 807, 807, 255, 255, 255, 255, 255, 807, 255, 9, 9, 9, 6094017203238770] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_10.r suffix156 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_10.r ([0, 9, 1524172210716023770, 2207774465083841550, 1536636292305757778, 3499304700862675074, 0, 807, 807, 807, 807, 807, 807, 255, 807, 255, 807, 255, 255, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 2783628381697088258, 9, 9, 2820069963895675674, 888892761594404046, 1054404274913682806, 3278628601990215698, 0, 807, 807, 807, 807, 1135, 807, 2540038967156849418, 1901964209005009658, 2738354942493334442] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_10.l suffix204 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_10.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_10.r suffix206 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_10.r ([0, 21, 1298658805931843014, 0, 807, 807, 807, 255, 255, 255, 255, 255, 255, 255, 255, 807, 807, 255, 807, 255, 807, 255, 255, 255, 1613515033038298510, 7716770292018502, 213845663824420862, 1182425751966719182, 2055025435061787806, 1087358599899913846, 0, 807, 807, 807, 807, 807, 807, 59465985921903146, 21, 51602276662562614, 21, 1586190159026593318, 321589221859360766] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.r T4_7.l T5_10.l suffix249 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.r T4_7.l T5_10.l ([0, 9, 0, 9, 807, 9, 1135, 1135, 1135, 9, 1733160187249829194, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 2795600680900256206, 3371569092713906182, 2273425016440112054, 0, 255, 255, 255, 255, 2948705475667411574, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 255, 255, 255, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 9, 9, 9, 9, 2237255482049914146, 0, 255, 255, 255, 255, 255, 255, 9, 1054908989406561178, 1143505295564399730, 0, 1135, 1135, 1135, 1135, 255, 255, 1135, 255, 1135, 3191126718600044550, 1967400144155132566, 0, 1135, 1135, 255, 1135, 1135, 1135, 255, 255, 1135, 255, 1135, 1135, 1135, 9, 460600637943220118, 9, 1931151444969587826, 0, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_7_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.l suffix372 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.l ([2058908339884242014] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_2_7_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.r suffix373 = some suffix374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.r ([3985693104103589218] ++ tail) = some tail from by
      intro tail
      rfl) suffix374
  | decide +kernel

theorem ok_root_2_7_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.l suffix374 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.l ([0, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 807, 807, 255, 255, 255, 807, 255, 255, 255, 807, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_2_7_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.r suffix407 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 255, 807, 807, 807, 255, 807, 807, 807, 255, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_2_7_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.l suffix440 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.l ([3960371764053344262] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

theorem ok_root_2_7_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.r suffix441 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.r ([4607242174115741966] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_7_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.l suffix442 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 807, 255, 255, 1135, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_2_7_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.r suffix475 = some suffix508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.r ([0, 807, 807, 255, 807, 4608173726492778566, 4607444475065664030, 255, 807, 807, 807, 255, 807, 4607953833058632158, 17, 255, 807, 807, 807, 255, 807, 1135, 17, 807, 807, 807, 807, 255, 807, 1135, 17, 255, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix508
  | decide +kernel

theorem ok_root_2_7_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.l suffix508 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_2_7_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.r suffix509 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_2_7_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.l suffix510 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 9, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_2_7_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.r suffix527 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.r ([3535482477864819114] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_2_7_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.l suffix528 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_2_7_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.r suffix529 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_2_7_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.l suffix530 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_7_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.r suffix555 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.r ([4273922759337981434] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_2_7_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.l suffix556 = some suffix557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.l ([4022090882468192438] ++ tail) = some tail from by
      intro tail
      rfl) suffix557
  | decide +kernel

theorem ok_root_2_7_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.r suffix557 = some suffix558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.r ([3697463118110795098] ++ tail) = some tail from by
      intro tail
      rfl) suffix558
  | decide +kernel

theorem ok_root_2_7_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.l suffix558 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 1135, 807, 255, 807, 1135, 807, 255, 807, 1135, 1135, 255, 255, 1135, 1135, 807, 1135, 1135, 1135, 807, 1135, 1135, 1135, 1135, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_2_7_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.r suffix587 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1135, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_2_7_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.l suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.l ([3806889475031203846] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_2_7_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.r suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_2_7_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.l suffix613 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.l ([0, 1135, 1135, 255, 255, 1135, 1135, 255, 1135, 1135, 1135, 255, 255, 1135, 1135, 255, 255, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_2_7_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.r suffix640 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.r ([0, 807, 807, 807, 807, 1135, 807, 807, 1135, 1135, 255, 807, 1135, 255, 807, 807, 807, 1135, 1135, 1135, 807, 1135, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_2_7_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.l suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_2_7_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.r suffix664 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_2_7_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.l suffix664 = some suffix674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.l ([0, 255, 255, 1135, 1135, 255, 255, 255, 1135, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix674
  | decide +kernel

theorem ok_root_2_7_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.r suffix674 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.r ([0, 807, 255, 807, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_2_7_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.l suffix679 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.l ([4220608995353698478] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_2_7_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.r suffix680 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_2_7_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.l suffix680 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.l ([0, 255, 1135, 255, 255, 1135, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_2_7_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.r suffix699 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.r ([0, 1135, 255, 807, 255, 1135, 255, 1135, 255, 1135, 1135, 1135, 1135, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.r T4_7.l T5_10.r suffix371 = some suffix713 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_2.r T4_7.l T5_10.r suffix372 = some suffix713
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix556)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_2_7_10_b5_b0
            · exact ok_root_2_7_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_2_7_10_b5_b2
            · exact ok_root_2_7_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
            · exact ok_root_2_7_10_b5_b4
            · exact ok_root_2_7_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_2_7_10_b5_b6
            · exact ok_root_2_7_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_2_7_10_b5_b8
            · exact ok_root_2_7_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
            · exact ok_root_2_7_10_b5_b10
            · exact ok_root_2_7_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
            · exact ok_root_2_7_10_b5_b12
            · exact ok_root_2_7_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
            · exact ok_root_2_7_10_b5_b14
            · exact ok_root_2_7_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix557)
            · exact ok_root_2_7_10_b5_b16
            · exact ok_root_2_7_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_2_7_10_b5_b18
            · exact ok_root_2_7_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
            · exact ok_root_2_7_10_b5_b20
            · exact ok_root_2_7_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_2_7_10_b5_b22
            · exact ok_root_2_7_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_2_7_10_b5_b24
            · exact ok_root_2_7_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_2_7_10_b5_b26
            · exact ok_root_2_7_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_2_7_10_b5_b28
            · exact ok_root_2_7_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
            · exact ok_root_2_7_10_b5_b30
            · exact ok_root_2_7_10_b5_b31

theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.r T4_7.r T5_10.l suffix713 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.r T4_7.r T5_10.l ([0, 21, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 8651986964572794, 1679222544292848994, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 900451652260652866, 648505159775192962, 1035093723992729954, 21, 1670065811599017626, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 810300495194196210, 0, 255, 255, 255, 255, 255, 255, 1135, 255, 21, 1035621213850682594, 0, 255, 255, 255, 255, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 1135, 1135, 1135, 255, 255, 255, 255, 8810431782066290, 21, 21, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 8704514289289650] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_2_7_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix856 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_2_7_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix889 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r ([0, 255, 807, 255, 807, 255, 807, 255, 807, 255, 807, 255, 807, 255, 255, 255, 255, 807, 807, 255, 807, 255, 807, 255, 807, 255, 807, 255, 807, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_2_7_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix922 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_7_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix951 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r ([0, 255, 39, 39, 39, 39, 39, 39, 39, 255, 807, 255, 39, 255, 39, 39, 39, 807, 807, 807, 807, 255, 807, 39, 39, 255, 807, 255, 807, 255, 255, 255, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_2_7_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix984 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_7_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1017 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r ([0, 255, 807, 255, 255, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 807, 255, 255, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_7_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1050 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l ([0, 255, 39, 255, 39, 255, 255, 255, 39, 255, 255, 255, 39, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_2_7_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix1083 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 255, 39, 39, 39, 255, 39, 39, 39, 255, 255, 39, 39, 255, 255, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_2_7_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix1116 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_2_7_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix1141 = some suffix1166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r ([0, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1166
  | decide +kernel

theorem ok_root_2_7_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix1166 = some suffix1167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l ([7992817566039646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1167
  | decide +kernel

theorem ok_root_2_7_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix1167 = some suffix1192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r ([0, 255, 255, 255, 807, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1192
  | decide +kernel

theorem ok_root_2_7_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix1192 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_2_7_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix1225 = some suffix1258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1258
  | decide +kernel

theorem ok_root_2_7_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix1258 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_2_7_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix1291 = some suffix1324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r ([0, 255, 255, 39, 39, 255, 255, 39, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 39, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1324
  | decide +kernel

theorem ok_root_2_7_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix1324 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l ([0, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 807, 807, 1135, 807, 1135, 807, 1135, 807, 807, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_2_7_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix1355 = some suffix1388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r ([0, 807, 807, 807, 807, 807, 807, 255, 807, 807, 807, 255, 807, 255, 807, 255, 255, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1388
  | decide +kernel

theorem ok_root_2_7_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix1388 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l ([0, 807, 255, 255, 255, 255, 255, 255, 255, 807, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_2_7_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix1399 = some suffix1430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r ([0, 807, 807, 807, 807, 255, 807, 807, 807, 255, 807, 807, 807, 255, 255, 255, 255, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 255, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1430
  | decide +kernel

theorem ok_root_2_7_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix1430 = some suffix1463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 807, 255, 255, 1135, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1463
  | decide +kernel

theorem ok_root_2_7_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1463 = some suffix1496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r ([0, 255, 807, 255, 807, 255, 807, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 255, 255, 255, 807, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1496
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
