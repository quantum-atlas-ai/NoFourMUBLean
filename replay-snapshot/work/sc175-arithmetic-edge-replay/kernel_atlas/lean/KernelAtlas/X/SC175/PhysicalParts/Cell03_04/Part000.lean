import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_4.v).add v.v) T1_3 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2110131541286853354, 1866831573848956062, 0, 34208013999492454, 0, 0, 0, 7240793839315362, 7521847666726938, 5, 989500627521879286, 7883130558868510, 0, 1143910962316450562, 2751186032027244914, 917353711569731198, 0, 0, 1580759885443725906, 2850195026800023810] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix20 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 889162718233685294, 1406390202168667718, 0, 0, 21, 5755122158554182, 6203902976478246, 21, 6782379996458110, 21, 6748075966475058, 21, 6131890321329446, 6589883588046150, 6678076170431050, 6836680449870498, 0, 0, 6923254949063394, 159613981289294942, 6844678161730082, 6527671499279058, 537160538823379962, 6449086021540282, 0, 21, 0, 7636969818732290, 8564364801398210, 747593550739641554, 8450273256977398, 1643055106712663170, 17, 1967639728365801478, 5, 17, 2795739693686775814, 530604443053333838, 8424623055703150, 1633925434343168610, 0, 0, 17, 3845542483230826502, 0, 0, 1706150016659233346, 2543493808474036586, 0, 2481479862657939818, 3512442678938805490, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add v.v) T1_3 T2_4 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_4 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix73 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix74 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([0, 3118770903052196450, 1749941623971650498, 0, 2244940960448388198, 3289362022617061922, 2992028119348550442, 1497431889718287878, 0, 707, 1295, 2298676275700571326, 3063962396579076842, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 1295, 2955476521562676162, 3698139245731387922, 259, 259, 1295, 1295, 259, 707, 2883783544688089970, 3671570080132503938, 259, 259, 707, 707, 1974496756653628694, 2757638980697594802, 5, 3083066372767586586, 1263956514389892454, 0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 707, 707, 707, 259, 259, 707, 707, 707, 707, 707, 707, 259, 707, 707, 707, 1830856119711440054, 2677233156033092330, 5, 3968320090499193146, 5, 2739233971618454522, 0, 259, 259, 5, 4192858292084545922, 259, 259, 259, 1295, 259, 259, 5, 4130212071138662666, 259, 259, 259, 259, 259, 259, 5, 4111793653050431714, 259, 259, 259, 259, 259, 259, 259, 5, 259, 259, 259, 259, 5, 3589798334602156658, 3788936271959693450, 2451667236830583690, 0, 259, 259, 5, 4049595389173594282, 259, 259, 259, 259, 259, 707, 5, 5, 259, 259, 259, 707, 259, 259, 5, 259, 259, 259, 259, 259, 259, 5, 259, 259, 259, 259, 5, 3441777191816272338, 0, 2676609466148854778, 2632039156242455410, 3324349796327627522, 5, 1480244426923055914, 0, 1016930774902906126, 2390290106428364850, 2542784148632853066, 5, 3433705789121083218, 3271233618470508906, 5, 5, 0, 5, 5, 4039736333630576714, 3886613937894201762, 5, 5, 4363995309811087266, 5, 5, 5, 3405414881510300226, 0, 4202533711251511034] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_2_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_0.l T5_7.l suffix259 = some suffix260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_0.l T5_7.l ([4609012358156105466] ++ tail) = some tail from by
      intro tail
      rfl) suffix260
  | decide +kernel

theorem ok_root_2_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_0.l T5_7.r suffix260 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_0.l T5_7.r ([4608976949985919902] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_2_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_0.r T5_7.l suffix261 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_2_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_0.r T5_7.r suffix261 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_2_0_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix262 = some suffix294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.l ([0, 3960459205576177266, 4410783803552990174, 3744172340540667962, 4140471309405255138, 4131411385132037570, 4608748827637564110, 3843058160030291938, 4356415513359668498, 3762801761187739130, 4186104769990230926, 3600514128395442074, 3978807494843553122, 3861793052189320522, 4393138462993728110, 3663450268458694450, 4131780434492245138, 4410094001739814490, 4608335836399846458, 4157822285790730274, 4500104447405921786, 4607953550025848234, 4608199780157670326, 4364671415459436458, 4607971176496256330, 4158459311045744114, 4518747100847203238, 3969185239091517338, 4365396332925269290, 4608643403286463206, 4122079078327457554, 4518395626493220002] ++ tail) = some tail from by
      intro tail
      rfl) suffix294
  | decide +kernel

theorem ok_root_2_0_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix294 = some suffix295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.r ([4608740151451730454] ++ tail) = some tail from by
      intro tail
      rfl) suffix295
  | decide +kernel

theorem ok_root_2_0_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix295 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.l ([4013939996611442850] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_2_0_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix296 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.r ([4608388376818631866] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_2_0_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix297 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.l ([0, 191, 191, 3968912839380686746, 4608362160380191762, 191, 191, 619, 619, 707, 4609196964559233302, 3717379209267205834, 4320773366476972958, 707, 707, 707, 707, 191, 191, 4607470245995837234, 4607830722199176394, 191, 191, 1295, 619, 4608318214274790458, 4608520545478779478, 4310962162228524674, 4608287535180923894, 707, 191, 707, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_2_0_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix330 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.r ([0, 4608731638550069454, 4572782087788396550, 4608538146254766654, 1279, 619, 4446663980582739974, 619, 619, 4591165256929329158, 4384026371243270150, 4609003725264806230, 4609047860063903798, 4419993638518841350, 4275896257146839046, 4608898438159950006, 1279, 4608270371771040230, 4608397889241268454, 4608068121987138350, 4608235204645863926, 191, 4608336522509672582, 619, 4608147458229330326, 4608652512417825054, 4608749303658455086, 4608459050120241758, 4608590999929700662, 4608564791745945758, 4545646363993882630, 4608353745869038054, 4608503262119870670] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_2_0_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix363 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.l ([0, 3644645119174384002, 4248026039345247858, 3261988916072290946, 3932787448546998370, 619, 619, 3216777229782489794, 619, 3519089159145060482, 4041444902751262138, 3334389008292649434, 3798197952473167722, 707, 4212397073717204218, 3298228433070332402, 3906099758720644858, 4112285556275157242, 4607593322478245490, 3662215967443786250, 4382404665375987762, 4274019645016512738, 619, 3743008322320603658, 4607197893487556546, 4049718414216927298, 4491044548902516146, 3698552198465067386, 4220828751648544610, 4211522777288669178, 4607909681171322122, 3788378089378027866, 4427695456323450578] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_2_0_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix396 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.r ([0, 1279, 1279, 1279, 1279, 619, 619, 619, 619, 4509792678150734598, 1279, 4221509723008988402, 1279, 1279, 1279, 1279, 1279, 4607865880801518722, 4608068122020676374, 4607681231835428346, 4607901048010540106, 619, 619, 619, 1279, 4608287586670281646, 4608441500892258886, 4581116515680220442, 4608313983514166126, 4608164690233041718, 4608336170896392670, 4607988820163376266, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_2_0_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix429 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.l ([4006101505203717226] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_2_0_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix430 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.r ([4492402209348124910] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_2_0_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix431 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.l ([3753566129801975658] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_2_0_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix432 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.r ([4384043277038773150] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_2_0_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix433 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.l ([0, 707, 4123309350026412494, 707, 4078071146901619566, 707, 707, 707, 707, 707, 707, 707, 3727133320297464806, 707, 707, 707, 707, 707, 4608986107334074766, 707, 4509687185163928422, 707, 707, 707, 707, 707, 4402303828655702390, 707, 4266976195265323870, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_2_0_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix466 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.r ([4411161983511224326] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_2_0_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix467 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.l ([3762344896926299786] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_2_0_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix468 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.r ([4590936412942655966] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_2_0_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix469 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.l ([4607707705770792354] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_0_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix470 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.r ([4608032954761421606] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_2_0_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix471 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.l ([4508303316492490834] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_2_0_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix472 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.r ([4607663682331014514] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_2_0_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix473 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.l ([0, 4607400220162004370, 4607699106760475630, 4571160437429090090, 4607479299158615370, 1295, 191, 1295, 1295, 4607804342501663962, 4608068096208978742, 4607540597417809538, 4607839501095634074, 259, 1295, 1295, 4607716604649997354, 4571160591595554274, 4607426702645617770, 4373002268229506882, 4607215691103274402, 259, 4607338956216501274, 4273923256543598346, 4544139088169829730, 4607461706947446090, 4607725417788867534, 4607233129013950130, 4607514414828061970, 259, 4607628883873440630, 4517117387636332130, 4607409076242269362] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_2_0_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix506 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.r ([4607857393368179294] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_2_0_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix507 = some suffix508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.l ([4400023780396054410] ++ tail) = some tail from by
      intro tail
      rfl) suffix508
  | decide +kernel

theorem ok_root_2_0_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix508 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.r ([4607452910837859466] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_2_0_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix509 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.l ([4608450147096818762] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_2_0_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix510 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.r ([4608669971702849990] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_2_0_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.l ([4328959080220792658] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_2_0_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix512 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_2_0_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix512 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.l ([0, 4608234775827776562, 4608441440762708614, 4508944675512055298, 4608217252269032438, 259, 707, 707, 707, 4437638404398818278, 4608854303327322590, 4239269240979051986, 4608599354269459302, 707, 707, 707, 707, 4607795537793606850, 4608041690775208766, 4607549393435465274, 4607821908892853386, 259, 4607936377942426326, 259, 4607707782803964962, 4608164484325934146, 4608379893881340590, 4607891994621605338, 4608146943620858898, 259, 4608270208771859006, 707, 4608015251115729822] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_2_0_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix545 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.r ([4608459273232457958] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_2_0_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix546 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.l ([4535658830927091258] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_2_0_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix547 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.r ([4608085568404218670] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_0.l T5_7.l suffix261 = some suffix548 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_2.r T4_0.l T5_7.l suffix262 = some suffix548
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix294)
            · exact ok_root_2_0_7_b4_b0
            · exact ok_root_2_0_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix296)
            · exact ok_root_2_0_7_b4_b2
            · exact ok_root_2_0_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
            · exact ok_root_2_0_7_b4_b4
            · exact ok_root_2_0_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_2_0_7_b4_b6
            · exact ok_root_2_0_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix433)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_2_0_7_b4_b8
            · exact ok_root_2_0_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
            · exact ok_root_2_0_7_b4_b10
            · exact ok_root_2_0_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
            · exact ok_root_2_0_7_b4_b12
            · exact ok_root_2_0_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_2_0_7_b4_b14
            · exact ok_root_2_0_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_0_7_b4_b16
            · exact ok_root_2_0_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix472)
            · exact ok_root_2_0_7_b4_b18
            · exact ok_root_2_0_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
            · exact ok_root_2_0_7_b4_b20
            · exact ok_root_2_0_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
            · exact ok_root_2_0_7_b4_b22
            · exact ok_root_2_0_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_2_0_7_b4_b24
            · exact ok_root_2_0_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_0_7_b4_b26
            · exact ok_root_2_0_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_2_0_7_b4_b28
            · exact ok_root_2_0_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
            · exact ok_root_2_0_7_b4_b30
            · exact ok_root_2_0_7_b4_b31

theorem ok_root_2_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_0.l T5_7.r suffix548 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_0.l T5_7.r ([0, 4608863373787160678, 4608599482649338454, 4464669445711224838, 4257653490730033158, 4608423942756122950, 4563581468909510662, 4167994360826765318, 4555039728631873542, 21, 4608138713613254838, 4607795752098202238, 4428596745666445318, 4608371286557614366] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_2_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_0.r T5_7.l suffix562 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_0.r T5_7.l ([0, 3527274846826273370, 4517714406025057914, 4076361865880484186, 3518957342303631626, 4230464034036557082, 4084807111177935258, 4499102800424916698, 4085360698387863722, 4607742667081373034] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_0.r T5_7.r suffix572 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_0.r T5_7.r ([0, 4608111690345218894, 4608854140135522742, 4607444028870771802, 4608085499642962670] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_2_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_0.l T5_7.l suffix577 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_2_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_0.l T5_7.r suffix577 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_2_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_0.r T5_7.l suffix577 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_2_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_0.r T5_7.r suffix577 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_2_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_0.l T5_7.l suffix577 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_0.l T5_7.l ([0, 3520231620204061510, 4096481266082684966, 3510846403940238810, 4105233378899280422, 4419843994114417190, 4465003143803076614, 4158248612834997650, 4608704967398171126, 3952260731484275238] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_2_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_0.l T5_7.r suffix587 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_0.l T5_7.r ([4024186658242510854] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_0.r T5_7.l suffix588 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_0.r T5_7.l ([3807574183908005690] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_2_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_0.r T5_7.r suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_0.r T5_7.r ([4230964732307374782] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_2_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_0.l T5_7.l suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_0.l T5_7.l ([4607980607899924082] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_0.l T5_7.r suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_0.r T5_7.l suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_0.r T5_7.r suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_0.l T5_7.l suffix591 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_0.l T5_7.l ([0, 4607224495911810578, 21, 4427045618113021346, 4607382868096443222, 4147822484286920610, 4436052671452169602, 4607751737783956746, 4607479470923875394, 4607866198185288206, 4508110188666451634, 4607488121038455850, 4219880163918546482, 4499103195092690202] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_2_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_0.l T5_7.r suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_0.l T5_7.r ([4607593725468664150] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_2_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_0.r T5_7.l suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_0.r T5_7.l ([4012714521428179130] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_2_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_0.r T5_7.r suffix607 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_0.r T5_7.r ([4237894038832285138] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_0.l T5_7.l suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_0.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_0.l T5_7.r suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_0.r T5_7.l suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_0.r T5_7.r suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_0.l T5_7.l suffix608 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_0.l T5_7.l ([0, 4608041862867100430, 4608389033387548870, 4607593520080254410, 4607988983162831646] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_2_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_0.l T5_7.r suffix613 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_0.l T5_7.r ([4140445860878278662] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_2_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_0.r T5_7.l suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_0.r T5_7.l ([4220495470490818346] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_2_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_0.r T5_7.r suffix615 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_2_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_0.v).add T5_7.v) T1_3 T2_4 T3_2 T4_0 T5_7 suffix258 = some suffix615 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_2 T4_0 T5_7 suffix259 = some suffix615
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix260)
            · exact ok_root_2_0_7_b0
            · exact ok_root_2_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
            · exact ok_root_2_0_7_b2
            · exact ok_root_2_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
            · exact ok_root_2_0_7_b4
            · exact ok_root_2_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_0_7_b6
            · exact ok_root_2_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_2_0_7_b8
            · exact ok_root_2_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_2_0_7_b10
            · exact ok_root_2_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_2_0_7_b12
            · exact ok_root_2_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_2_0_7_b14
            · exact ok_root_2_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_0_7_b16
            · exact ok_root_2_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_0_7_b18
            · exact ok_root_2_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_2_0_7_b20
            · exact ok_root_2_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_2_0_7_b22
            · exact ok_root_2_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_0_7_b24
            · exact ok_root_2_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_0_7_b26
            · exact ok_root_2_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
            · exact ok_root_2_0_7_b28
            · exact ok_root_2_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
            · exact ok_root_2_0_7_b30
            · exact ok_root_2_0_7_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
