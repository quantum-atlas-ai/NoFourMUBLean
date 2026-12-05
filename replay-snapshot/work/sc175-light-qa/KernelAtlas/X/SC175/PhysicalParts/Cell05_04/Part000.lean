import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_4.v).add v.v) T1_5 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2336075187308907282, 0, 0, 3021234630742251802, 2624758562795661754, 3382137580068804762, 3300123453339736202, 3111032974251968314, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix9 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 3263967863848835362, 0, 2651098463846049906, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix16 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2731128302759582370, 0, 0, 0, 0, 13, 0, 13, 2075398572843709882, 0, 1976970290767697818, 0, 0, 575990288636441850, 2057623209666146374, 1724022688445363086, 0, 2868182720804983978, 2741506590303950450] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix35 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3463953176728705474, 3481888053801262002, 3278628090905336810, 0, 0, 0, 0, 1254780268601642390, 559594252174527914, 0, 2678933698873808386, 0, 2804867362378606946, 2760702289880856426, 3219981834162132738, 1016590865737497354, 0, 0, 2499494529073714418, 0, 234184162413447858, 8274093949720114, 2283137811793432582, 1868991225898365374, 8275441948857086, 1629767934555452354, 1724805198053511174, 2705939734197490842, 2561398571265013010, 1940029505283276806, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix66 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1882889690049138686, 0, 3201887815657986194, 3057615882641352002, 2759912449312065314, 2364387674526126494, 2004002946860528606, 918731893199615506, 2507562643387768838, 2192363699194183686, 2993015404095898518, 2947398547854936010, 2902353463430531234] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix79 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3008413111991920794, 3188556873681496178, 2756210129961956602, 3216777485609857230, 2837275172362531970, 0, 2740699854583447574, 2821835016075378742, 2901606783886329178, 3099615624799577554] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix89 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2603493997476202266, 0, 0, 2486601960618302354, 2404930546438364082, 2523105226969295910, 2432233318237879614, 17, 2756210454529326174, 2774516390385674634, 2738988455272614610, 3062456005992327930, 0, 2305851183621524242, 2269822420672654606, 17, 2603088222458866578, 2756211609791408490, 2810254942322273178, 17, 2900326308618193506, 0, 2586660933244644446, 2505038043311377878, 2658867974963916430, 3062463543509180206, 3297714072143482878, 2766620934824938370, 0, 2324191114222686206, 2532670953281478654, 2765217662708846014, 3108247088469020670, 2955073697361759614, 3197563969369926830, 0, 5, 2269821490330425386, 2558052064009573182, 2929356642023124998, 1750530060177120574, 169521142154027006, 1936555452786534642, 0, 0, 3637441536783069190, 0, 2559597095571636918, 2838433244560482638] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add v.v) T1_5 T2_4 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix138 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

noncomputable def run_root_7_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_1.v).add v.v) T1_5 T2_4 T3_7 T4_1 v

theorem ok_root_7_1_0 : run_root_7_1 T5_0 suffix140 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_7_1_1 : run_root_7_1 T5_1 suffix140 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_1 ([0, 2604974347377531506, 2777500546691494422] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

theorem ok_root_7_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_2.l suffix144 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_2.l ([0, 2531452981240376702, 2270499590198565674, 2523018052018223378] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_7_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_2.r suffix148 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.l T4_1.l T5_2.r ([1446253418648695814] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_7_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_1.r T5_2.l suffix149 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.l T4_1.r T5_2.l ([0, 9, 2549625490380844542, 9, 2558843572529729110, 2730226520125791210, 0, 519, 519, 519, 2144249155380989734, 2603730043811966670, 519, 519, 519, 519, 519, 519, 2477480102916042590, 9, 2468525624384827278, 2243442739342052966, 2639855692343389750, 1271, 2936688475672243926, 9, 519, 3044880385485954326, 3396274938694573334, 519, 2766426523131002038, 0, 519, 519, 519, 195, 519, 519, 195, 195, 519, 519, 519, 519, 519, 519, 519, 195, 9, 2459588725154762670, 9, 9, 9, 1271, 9, 195, 9, 519, 9, 519, 3333294869705801110, 519, 3279330778884939254, 519, 3017647544050384350, 3044915148951313982, 3233978380961233770, 3671363075698326506, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 2639908726599625942, 9, 2568132843761789586, 9, 0, 9, 9, 9, 1271, 9, 9, 867, 9, 1271, 9, 2655384949761647942, 9, 9, 9, 9, 9, 3044942069806234758, 3063167316850130166, 3342434697551059194, 3739898783668876234] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_7_1_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix271 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l ([2261087701944807134] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_7_1_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix272 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r ([1846484407232810950] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_7_1_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix273 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l ([2270340959875804998] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_7_1_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix274 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r ([1873866361418371070] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_7_1_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix275 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l ([911112029316576794] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_7_1_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix276 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r ([532669400720807738] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_7_1_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix277 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l ([0, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 519, 519, 519, 519, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_7_1_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix310 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r ([0, 519, 1140351806935109630, 195, 1162957688709500926, 519, 618598433083837942, 195, 519, 519, 519, 519, 519, 519, 519, 195, 519, 1577042400228708350, 1234883461468639230, 1586137483129384958, 1262001738963423230, 1271, 780701631289478598, 195, 771712024178748974, 519, 519, 519, 519, 519, 519, 195, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_7_1_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l ([2738196115545472574] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_1_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r ([2377908502198488606] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_7_1_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l ([2783363812562083622] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_7_1_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r ([2395922806008909686] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_7_1_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix347 = some suffix374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix374
  | decide +kernel

theorem ok_root_7_1_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix374 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r ([0, 519, 1864630575766294526, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 2386915864342925270, 1936661893043302398, 519, 519, 1810552599291096694, 1270903497111227638, 519, 519, 2864296819379957430, 2449966147725373222, 519, 519, 519, 1891520549979950494, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_7_1_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix404 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_7_1_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix437 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 395, 519, 395, 519, 395, 519, 395, 519, 519, 519, 395, 519, 519, 519, 519, 519, 395, 395, 395, 519, 395, 519, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_7_1_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix470 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l ([2441495638549663094] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_7_1_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix471 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r ([2134917170699161214] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_7_1_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix472 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l ([2450713737878375918] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_7_1_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix473 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r ([2135172059828113174] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_7_1_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix474 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l ([1830220663507866578] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_7_1_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix475 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r ([0, 13, 13, 13, 1271, 13, 1963850676452847614, 13, 1999993659522641918, 13, 1424157825547775222, 13, 1271, 1140708126309747998, 13, 13, 13, 2063008981468680190, 13, 13, 13, 1271, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_7_1_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix498 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l ([0, 1271, 1271, 9, 1973332478192029694, 1271, 1271, 1271, 1271, 1271, 1271, 867, 519, 1271, 519, 519, 519, 9, 2027252691484364798, 9, 2027349362633396222, 1271, 1271, 9, 1271, 9, 2396389179042131870, 867, 867, 1271, 1271, 867, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_7_1_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix531 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r ([0, 1658080865254428670, 13, 1667175948146716670, 1352038598560927742, 1271, 13, 1271, 924816819239448046, 2018113490922819582, 1666947387267731454, 867, 1676068849865920510, 1271, 1271, 519, 1271, 13, 1730200023252881406, 13, 1271, 13, 1271, 13, 2072130392535658494, 13, 867, 1739084146058924030, 1271, 1271, 867, 1271] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_7_1_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix563 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l ([2855474659899469094] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_7_1_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix564 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r ([2567059978320604550] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_7_1_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix565 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l ([2873726282337496494] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_7_1_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix566 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r ([2603123865012563654] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_7_1_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix567 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l ([0, 3152720451578326614, 2837363379812437766, 3116753167080926886, 2819410468054716246, 3463565462631521162, 2810438826834549910, 1271, 519, 3598488235282824726, 519, 3805548522757667546, 519, 519, 2846476188017987206, 3107833997475851830, 2828514484462218966, 2891653273967651706, 3441223412124728226, 1271, 3287731597476912702, 3787710080434625282] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_1_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r ([1896749914054427534] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_7_1_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix590 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 867, 867, 867, 867, 1271, 1271, 867, 867, 867, 867, 867, 867, 4265249103027165938, 867, 867, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_7_1_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix623 = some suffix656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r ([0, 519, 2062982395906256894, 519, 519, 519, 519, 519, 519, 519, 395, 519, 395, 519, 395, 519, 395, 2495204539593265118, 2116999314698956798, 867, 867, 1271, 1271, 867, 867, 867, 2558052641517481958, 867, 395, 1271, 2252793769331008346, 519, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix656
  | decide +kernel

theorem ok_root_7_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.l T4_1.r T5_2.r suffix270 = some suffix656 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.l T3_7.l T4_1.r T5_2.r suffix271 = some suffix656
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix272)
            · exact ok_root_7_1_2_b3_b0
            · exact ok_root_7_1_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix274)
            · exact ok_root_7_1_2_b3_b2
            · exact ok_root_7_1_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
            · exact ok_root_7_1_2_b3_b4
            · exact ok_root_7_1_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
            · exact ok_root_7_1_2_b3_b6
            · exact ok_root_7_1_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_7_1_2_b3_b8
            · exact ok_root_7_1_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_7_1_2_b3_b10
            · exact ok_root_7_1_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix374)
            · exact ok_root_7_1_2_b3_b12
            · exact ok_root_7_1_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_7_1_2_b3_b14
            · exact ok_root_7_1_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
            · exact ok_root_7_1_2_b3_b16
            · exact ok_root_7_1_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
            · exact ok_root_7_1_2_b3_b18
            · exact ok_root_7_1_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_7_1_2_b3_b20
            · exact ok_root_7_1_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix531)
            · exact ok_root_7_1_2_b3_b22
            · exact ok_root_7_1_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
            · exact ok_root_7_1_2_b3_b24
            · exact ok_root_7_1_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_7_1_2_b3_b26
            · exact ok_root_7_1_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_7_1_2_b3_b28
            · exact ok_root_7_1_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
            · exact ok_root_7_1_2_b3_b30
            · exact ok_root_7_1_2_b3_b31

theorem ok_root_7_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_2.l suffix656 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_2.l ([0, 1425279198737461334] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_7_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_2.r suffix658 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_5.l T2_4.l T3_7.r T4_1.l T5_2.r ([0, 628309320134587094, 1461668765135331462, 925784390420955790, 1695776257606320134] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_7_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_1.r T5_2.l suffix663 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_5.l T2_4.l T3_7.r T4_1.r T5_2.l ([0, 2749177582661399618, 1578304287484670870, 2007213113400620282, 0, 1313483312873862650, 519, 1282529654917297790, 195, 1984893119186300934, 548201367584372050, 967585394323355030, 195, 519, 519, 519, 195, 5, 519, 1502906532201756010, 519, 1592904714993792170, 1271, 1710481905440007498, 195, 2336042343795253254, 782648393313809366, 1247112362381538322, 603366308813206502, 4175933214021384170, 519, 2142330087008105694, 519, 1736825865737597986, 1376546936579945474, 1786840257065382958, 1363594500273861650, 1723755208404197382, 1512252385341207590, 796395811133977574, 3163639686023344454, 4023975369529881494, 0, 519, 519, 519, 519, 5, 519, 519, 519, 5, 519, 4608756976564745682, 519, 519, 3853515729751142406, 519, 519, 519, 519, 0, 2930740185629523974, 5, 2903679254495977478, 5, 2344277259180257286, 3335023989179937542, 0, 9, 1271, 9, 1787083338653353106, 1471655776083951622, 2570300013320830982, 1224832601613239002, 4338146681183794786, 1271, 9, 2214581856194298774, 1664975525103268498, 2129351597719810742, 1724181893609419342, 9, 9, 1813964429023223814, 3779868750052513010, 3617747753401456482, 2025492549765951698, 2206177339635380510, 2155942605972971526, 1287838505405247722, 3190969834329657350, 0, 4500706474145608606, 4608854025628898514, 4581691913442161898, 3263641846096379910, 2218895713536832194, 4609073670768177870, 519, 3682431961029152774, 4608986602654355870, 4608889742354690910, 3164580491284856838, 2651461476002296074, 4609170548025225886, 3529327492293550086, 2128823506727596546] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_7_1_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.l suffix773 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.l ([0, 636762364957510322, 339894226011154994, 519, 519, 7885257858311202, 21, 519, 519, 519, 519, 519, 519, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 519, 519, 1271, 1271] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_1_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.r suffix798 = some suffix799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.r ([6482228988298550] ++ tail) = some tail from by
      intro tail
      rfl) suffix799
  | decide +kernel

theorem ok_root_7_1_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.l suffix799 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.l ([0, 519, 519, 195, 195, 7734619046507906, 7770882895513202, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195, 1271, 1271, 195, 195, 1271, 1271, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_7_1_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.r suffix832 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.r ([0, 519, 21, 195, 195, 21, 195, 519, 519, 195, 519, 519, 519, 195, 519, 1271, 241122897833196210, 195, 241131693892557618, 1271, 21, 195, 7788612637439850, 519, 519, 195, 519, 519, 1271, 195, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_7_1_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.l suffix863 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.l ([953864453850734598] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_7_1_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.r suffix864 = some suffix865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.r ([8355385712779382] ++ tail) = some tail from by
      intro tail
      rfl) suffix865
  | decide +kernel

theorem ok_root_7_1_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.l suffix865 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.l ([0, 288009111958224902, 21, 261145706580303878, 195, 1679118893938966534, 900313427889274886, 165786319245538482, 519, 1823286652548628486, 21, 828194673324032006, 8830435242164334, 810312113256366086, 8927106458194078, 1886170204772270086, 1271, 400308111732110086, 1271, 1976303563971690502, 1499133470630944774] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_7_1_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.r suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.r ([8557485532791118] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_7_1_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.l suffix887 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 2037266916006866950, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_7_1_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.r suffix902 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.l T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 763311756216050858, 421284475441809034, 519, 519, 519, 8505254569279646, 2244748381554987014, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_7_1_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.l suffix923 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.l ([0, 519, 519, 519, 195, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_7_1_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.r suffix956 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_1.r.r T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 395, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_7_1_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.l suffix989 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.l ([1966870114442166278] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_7_1_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.r suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.l T5_2.r.r ([1264471815936557062] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_7_1_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.l suffix991 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.l ([0, 519, 519, 519, 519, 2363524655549194246, 1922356962324889606, 519, 519, 519, 519, 2480442486982770694, 519, 519, 519, 1994282795213529094, 2417497611123720198, 2039362668931809286, 519, 519, 519, 519, 2723645332316831750, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_7_1_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.r suffix1015 = some suffix1041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_1.r.r T5_2.r.r ([0, 519, 519, 519, 519, 21, 519, 519, 519, 519, 519, 519, 519, 720257730234138630, 519, 519, 1553123889509072902, 1598203763235733510, 1098533281149173766, 519, 519, 519, 519, 2003316356960763910, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix1041
  | decide +kernel

theorem ok_root_7_1_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.l suffix1041 = some suffix1042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.l ([912334918120370462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1042
  | decide +kernel

theorem ok_root_7_1_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.r suffix1042 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.l T5_2.r.r ([659812527280915290] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_7_1_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.l suffix1043 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.l ([0, 1271, 1271, 1271, 195, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 519, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_7_1_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.r suffix1076 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_1.r.r T5_2.r.r ([0, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 519, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271, 1271] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_7_1_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.l suffix1109 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.l ([1669703689253879814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_7_1_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.r suffix1110 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.l T5_2.r.r ([1016888859798962182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_7_1_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.l suffix1111 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.l ([0, 1228839023642550278, 1271, 1219937308885155846, 1271, 1271, 1271, 1271, 1271, 1661104821855084550, 2102316452661870598, 1697177504925310982, 1271, 1535030884281425926, 1271, 1271, 1271, 1271, 1271, 2192326924039004166, 1859219130504945670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_7_1_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.r suffix1132 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_1.r.r T5_2.r.r ([918091087331581958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
