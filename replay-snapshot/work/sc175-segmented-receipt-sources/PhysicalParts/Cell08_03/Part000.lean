import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_3.v).add v.v) T1_8 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2516658941390094342, 17, 17, 2840235340032663558, 3262879556262412294, 3441594400498049030, 3352520901752517930, 2848749907083788294, 0, 1396115255290114278, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix13 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2363825102076810246, 2219143336213250054, 2426010513359101958, 17, 2985533094325240158, 2696669581110075398, 2660012181821030406, 2911563893335924742, 3144163448064034058, 3521171393660870678, 0, 1, 1, 3081121850137600254, 0, 1, 0, 2838917030573293582, 2911291283699458462, 2614782968272527366, 3343302227042426886, 2875824169938141190, 0, 3119098980903613382, 3688293588908957702, 4087152319464947718, 0, 2975158285203873798, 1, 2813485580344754182, 0, 0, 0, 1, 3119919075458220038, 1993927497152536582, 981781508491629406] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix50 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3056851576030840258, 3174534959841902598, 1, 2948774273124640106, 3147443096638980102, 0, 1, 0, 0, 0, 0, 3538221384992743430, 4259512758987919366, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix65 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2984534832255199618, 0, 0, 0, 3417753238399217670, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix72 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4520584414849209706, 3736152365299033554, 2695890998549024774, 1, 2947669842094546950, 3942304224198042398, 4042290336998273198, 0, 0, 4300942463090934818, 3735914050085720990] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3762778199006791410, 9, 3021183693703644102, 17, 2371781979965182238, 2506344170276753414, 3027103501189459974, 3387769146378215430, 3253589376845660166, 2443258376834330630, 2964132159867719686, 3242598323692041078, 3527974917705768966] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix96 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3510998677720205106, 3555920238885177386, 3146540929941833434, 2822927891651761354, 9, 2453685748696199174, 1, 17, 2355090418496992190, 5, 2074815784034078726, 5, 5, 1956640292798353414, 2162632677352535402, 5, 1757567604857237726, 2532213232545853446, 2677102313380315142, 2045789655600723130, 2504008430410528674, 2458972606699131750, 2873594447796166662, 2883722942324547590] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix120 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 2846785135714976430, 3071463182130882146, 0, 2739336461779476510, 3206659690869203718, 2821499388501737478, 2156430880938127742, 2326894758661025798, 953696810650563430, 1336340077613150294, 7582797631470090, 7240206096774434, 483480287045482202, 0, 0, 1758666850213244934, 2361384549896916998, 2506070968966569990, 7505578188247814, 0, 1043263933512676278, 2460692379258744838, 826432019520026178, 637790378077975602, 5, 1903239639456543182, 0, 404441963157254358, 2164869626376998918, 2074024754045333510, 2443670943423418374, 1316821059470618734, 2396239000537493510, 2613576432138076166, 7223485113488834, 7802813056218186, 0, 2640040164486041606, 21, 312520568500909970, 6960804049638794, 3055131658856935430, 5, 5, 1668323052636599450, 883939323924182078, 6432421656807578, 738927149016151930, 532082126158296530, 0, 2767111574700646558, 251041658788791174, 1471393518581769434, 591706305350070778, 2453349099604148342, 447340605021644418, 721984994594477210, 9, 2766435304859119622, 5, 0, 5, 5, 5, 5, 1767360410089943474, 0, 1669156606281294526, 2696117487152267270, 1657332120659237234, 0, 5, 2162219730356662422, 88131227265004850, 852855389471896802, 5, 5, 2224785880788947934, 6740540871669418, 816118232640386690, 5, 1775714355476690130, 0, 2864781178273124358, 2802710985430392838, 0, 1632383113617208150, 2271129224099681354, 3269982410736357382, 1712630093663786626, 311276138590630366, 2468658687706662282, 2325277577498850230, 2505781679109435694, 3171123472227012870, 0, 1650836802153476270, 2307377923779907982, 1, 3198807712581165062, 3796542876421996550, 1515183542399463430, 470589743792365574, 1221377097468883230, 2685406885517680646, 2695433258291228678, 1, 3207885713273442310, 1, 2585224513229771710, 0, 13, 1, 2981682017708033266, 3134874774369862278, 13, 3760672734430212102, 1, 2577610489722474502, 2695398151815143430, 2911026151561232390, 2918340155186848678, 3206930991589834758, 0, 3359693309141836550, 1829085967943768042, 198166779753100506, 2738197264024659770, 3688983370411536390, 2432533064409150522, 1220790937513358130, 3350686624075805542, 468382036112836574, 17, 17, 1125907096080537026, 17, 0, 3760776748390785030, 9, 3706470274701280166, 4147875347692994822, 1604142505205793182, 771956629844726586, 923312690366513846, 1185686010514719402, 3626710520048672774, 4148060184669421574, 924001538697850946, 3073910094755930118, 1819462362289537030, 3662765637050433542, 9, 771024222509557386, 9, 3125505846135134226, 1383729465088865674, 4148410938554580998, 1185196659121996902, 1384163986931045374, 3832570613727962054, 3734528244881695550, 2765218097955858218, 0, 3170542485233084154, 3395722329946555762, 3332672029078177514, 3697463401025708958, 4273923759160827958, 3823564096446333902, 3287635603802208410, 3517318932237465578, 17, 4120800869963908162, 3778527709862536762, 0, 5, 3100071498388271110, 3733870411926720518, 17, 3387576137289682950, 17, 5, 0, 3172699868790861830, 3263166921732710406, 3608696524486373382, 1, 3460534060692099078, 3555715609128443910, 4175309948410626054, 4059152077545594886, 3379821162114912262, 3779824110808428550, 3744392701335576582, 3053448336493110482, 3450134390123544582, 0, 1574301170504536070, 2496809752083144710, 3108893621439479814, 0, 2830012942707246122, 3609390051875676166, 9, 9, 3009204162322047110, 2812166632037851190, 3001765042047205382, 3235275790931517446, 0, 0, 1747757291911697762, 2053649467863955378, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add v.v) T1_8 T2_3 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_3 T3_8 T4_0 v

theorem ok_root_8_0_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_0.l suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_0.l ([2333568290752710546] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_8_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_0.r suffix338 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_0.r ([0, 13, 13, 13, 13, 13, 13, 2460038516267820594] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_8_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_0.l suffix346 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_8_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_0.r suffix346 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_8_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_0.l suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_0.l ([1533154207709796682] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_0.r suffix347 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_0.r ([0, 13, 13, 13, 1659527753469433594, 9, 1245583366736132170, 13, 13, 13, 466390795032341282, 13, 1632093065859459082, 13, 1281260423113263530, 1024748895838579042, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_8_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_0.l suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_8_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_0.r suffix364 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_0.r ([1974366637715400602] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_8_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_0.l suffix365 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_8_0_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_0.r suffix365 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_0.r ([0, 2937156193559557346, 3144488902429454870] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_8_0_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_0.l suffix368 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_8_0_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_0.r suffix368 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_8_0_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_0.l suffix368 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_0.l ([2118551524235950058] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_8_0_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_0.r suffix369 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_0.r ([0, 2082909927108973778, 1605862403393976034, 1984182244020270370, 2190345604850472706, 2190530451653154082, 2559298027440493954, 1650493882467711082, 1515605847511857034, 1974383765760276554, 1893468626308134754, 2595678229968180458, 2857124528637522286, 2001739357361551114, 2011001617544361298, 2343819638333642050] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_8_0_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_0.l suffix385 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_8_0_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_0.r suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_0.r ([2595810600859833466] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_8_0_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_0.l suffix386 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_0.l ([2765218466668382626] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_8_0_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_0.r suffix387 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_0.r ([0, 13, 13, 13, 3386715361475634818, 13, 2810571620146325514, 13, 2657132505936829550, 3440758085261551714, 3026427305419606602, 3125506463348087298, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_8_0_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_0.l suffix400 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_8_0_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_0.r suffix400 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_0.r ([3080470921930205370] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_8_0_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_0.l suffix401 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_0.l ([1820237098102541202] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_8_0_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_0.r suffix402 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_0.r ([0, 13, 1370506056523353034, 13, 13, 439061377607118038, 13, 1973596979852536394, 0, 1183, 1183, 1183, 13, 1183, 1183, 1183, 307, 1183, 1183, 1183, 1183, 13, 1183, 13, 307, 13, 13, 13, 13, 13, 307, 13, 1183, 13, 307, 13, 1183, 13, 13, 1114205488291605354, 0, 13, 13, 13, 13, 13, 241333778577353886, 13, 13, 13, 1183, 13, 1183, 880572066391903002, 655576811566771010, 13, 934430758715132730, 13, 627939883022503406, 13, 13, 286009358492519918, 7006015394360950, 13, 13, 1163595559444147246, 943077507494661270, 13, 1183, 619178887878200510, 223090904987397502, 13, 835087873360407758, 13, 1559727608984382170, 13, 1712168300835995126, 636744773222883086, 2360176473044954142, 0, 13, 13, 13, 13, 13, 1514141858090507990, 13, 13, 13, 307, 13, 13, 1991312311856737462, 307, 13, 13, 13, 2540486940944244086, 13, 1927971646950399878, 1928410885076819630, 13, 2882312220673817726, 2972384024737135814, 13, 3071463199108152306, 2279032515417464414, 2270262416073825894, 13, 2648125203351182822, 2792240528472415162, 1388326940705410350, 1077798469249269246, 13, 1937357077576875254] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_0.l suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_0.r suffix517 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_0.r ([2613855795687528490] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_8_0_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_0.l suffix518 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_0.l ([3017419830843656186] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_8_0_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_0.r suffix519 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_0.r ([0, 3895621870319690558, 3260641311264999042, 3616399276817056774, 3490298298389267914, 3742499954190644070, 4139168067579219974, 3769520634721797658, 3314657501065742450, 3598384097763166018, 3481290550216697866, 3607391339314095706, 4120801371079353326] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_8_0_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_0.l suffix532 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_8_0_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_0.r suffix532 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_8_0_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_0.l T5_0.l suffix532 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_0.l T5_0.l ([2459290847757150794] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_8_0_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.l suffix534 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.l ([2423781020486379594] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_8_0_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.r suffix535 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.r ([0, 1183, 1183, 13, 1183, 1992020310226815146, 1183, 13, 1183, 3027201797660153138, 1183, 13, 1183, 2343300917953255146, 1183, 2613055349836592906, 1183, 2801687565460359330, 307, 13, 1183, 2126719367023872466, 307, 13, 1183, 3260887601542587994, 3733554456385381466, 3386742100713834210, 1183, 1215, 1183, 1215, 1183] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_8_0_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.l suffix568 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_8_0_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.r suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.r ([2900810737828407098] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_8_0_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.l suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.l ([1623032823649552802] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_0_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.r suffix571 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.r ([0, 1533163063932258682, 215, 13, 215, 1173244349260925450, 215, 1407115042334009858, 215, 1215, 215, 1215, 215, 215, 215, 215, 215, 1469743576881122018, 1183, 13, 1183, 1006417915289447250, 215, 1316726725444954970, 215, 1215, 215, 1215, 215, 1215, 215, 1215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_0_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.l suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.l ([2108810521253513642] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_8_0_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.r suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.r ([2054930053689092322] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_8_0_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.l suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.l ([2964072238039799178] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_8_0_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.r suffix607 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.r ([0, 3509042891349324398, 3833530342384283654, 3625775927972565846, 4139071936325832806, 1215, 2946923730632012486, 1215, 3243576743809446678, 3833477625829912646, 1, 1215, 3352388005414301846, 1215, 3698536736956084326, 3841676031462511454, 4508146903383830534, 3769521551904236722, 4147823688981373638, 1215, 87, 1215, 1215, 4400113425938452486, 4166760788452069382, 4174845372347470406, 4535317622844395526, 1215, 1215, 1215, 1215] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_0_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.l suffix638 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_0_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.r suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.r ([3634659982444663678] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_8_0_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.l suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.l ([2082347011514996698] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_8_0_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.r suffix640 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.r ([0, 1215, 215, 1215, 215, 215, 215, 215, 215, 1215, 215, 1215, 215, 1215, 215, 1215, 215, 1215, 215, 1215, 215, 1215, 215, 1215, 215, 1215, 1215, 1215, 215, 1215, 215, 1215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_8_0_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.l suffix673 = some suffix674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.l ([2523079951086835674] ++ tail) = some tail from by
      intro tail
      rfl) suffix674
  | decide +kernel

theorem ok_root_8_0_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.r suffix674 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.r ([2703268079872439786] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_8_0_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.l suffix675 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.l ([2846283748983220802] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_8_0_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.r suffix676 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.l T5_0.r.r ([0, 87, 87, 13, 3260614545979591034, 87, 87, 13, 2774349309071936258, 87, 87, 3413736915795322922, 3616398710392219506, 87, 87, 1215, 3269621976709990594, 87, 87, 3215578352439036546, 3341678987730254434, 87, 87, 2900326704672062434, 2999405733692898306, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_8_0_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.l suffix709 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.l ([3089477785590876658] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_8_0_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.r suffix710 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_0.l.r T5_0.r.r ([3233592939726055778] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_8_0_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.l suffix711 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.l ([1829437811311348674] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_8_0_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.r suffix712 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.l T5_0.r.r ([0, 1622470140628978758, 87, 2072429881351490522, 2036401084571307046, 906995933800172838, 546927866103574046, 1442466892879981726, 1271426864255814958, 87, 87, 1215, 1215, 1215, 87, 1215, 215, 87, 87, 2342162074585464134, 2369060527499771438, 1068712104742350574, 87, 1667211468326735382, 1514097877474484030, 87, 87, 87, 87, 87, 87, 1215, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_8_0_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.l suffix745 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.l ([2495363626087304034] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_8_0_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.r suffix746 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_0.l.r T5_0.r.r ([0, 13, 13, 13, 13, 1766413805133892742, 13, 1215, 1215, 13, 13, 1215, 1215, 1215, 1215, 13, 2702168475744984334, 13, 13, 2054125212563881526, 13, 1215, 1215, 13, 3125506505660607170, 1215, 1215, 1215, 1215] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_8_0_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.l suffix775 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.l ([3296643479666821042] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_8_0_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.r suffix776 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.l T5_0.r.r ([0, 87, 87, 3706470754127398506, 4012715271467959594, 87, 87, 1215, 87, 87, 87, 4021722599194657906, 4454067837432537734, 87, 87, 1215, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_8_0_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.l ([3368700799204018226] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_0_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.r suffix810 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_0.l.r T5_0.r.r ([3688456218606421690] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_8_0_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.l suffix811 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.l ([2360625072511289786] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_0_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.r suffix812 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.l T5_0.r.r ([0, 87, 87, 1215, 87, 87, 87, 1215, 215, 87, 87, 1215, 87, 87, 87, 1215, 215, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_8_0_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.l suffix845 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.l ([2954475701163821482] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_8_0_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.r suffix846 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_0.l.r T5_0.r.r ([0, 1215, 1215, 1215, 1215, 1215, 215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 87, 1215, 1215, 1215, 1215, 1215, 1215] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_8_0_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.r T4_0.l T5_0.r suffix533 = some suffix879 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.r T4_0.l T5_0.r suffix534 = some suffix879
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix535)
            · exact ok_root_8_0_0_b29_b0
            · exact ok_root_8_0_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_8_0_0_b29_b2
            · exact ok_root_8_0_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_8_0_0_b29_b4
            · exact ok_root_8_0_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_8_0_0_b29_b6
            · exact ok_root_8_0_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_8_0_0_b29_b8
            · exact ok_root_8_0_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
            · exact ok_root_8_0_0_b29_b10
            · exact ok_root_8_0_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_8_0_0_b29_b12
            · exact ok_root_8_0_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_8_0_0_b29_b14
            · exact ok_root_8_0_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
            · exact ok_root_8_0_0_b29_b16
            · exact ok_root_8_0_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
            · exact ok_root_8_0_0_b29_b18
            · exact ok_root_8_0_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_8_0_0_b29_b20
            · exact ok_root_8_0_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
            · exact ok_root_8_0_0_b29_b22
            · exact ok_root_8_0_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
            · exact ok_root_8_0_0_b29_b24
            · exact ok_root_8_0_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_8_0_0_b29_b26
            · exact ok_root_8_0_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_8_0_0_b29_b28
            · exact ok_root_8_0_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_8_0_0_b29_b30
            · exact ok_root_8_0_0_b29_b31

theorem ok_root_8_0_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_0.l suffix879 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_8_0_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_0.r suffix879 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_3.r T3_8.r T4_0.r T5_0.r ([0, 13, 3027078652617442906, 2945380541762185962, 3395722603084441754] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_8_0_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_0.v).add T5_0.v) T1_8 T2_3 T3_8 T4_0 T5_0 suffix336 = some suffix884 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_8 T4_0 T5_0 suffix337 = some suffix884
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
            · exact ok_root_8_0_0_b0
            · exact ok_root_8_0_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_8_0_0_b2
            · exact ok_root_8_0_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_0_b4
            · exact ok_root_8_0_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
            · exact ok_root_8_0_0_b6
            · exact ok_root_8_0_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
            · exact ok_root_8_0_0_b8
            · exact ok_root_8_0_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_8_0_0_b10
            · exact ok_root_8_0_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_8_0_0_b12
            · exact ok_root_8_0_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
            · exact ok_root_8_0_0_b14
            · exact ok_root_8_0_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
            · exact ok_root_8_0_0_b16
            · exact ok_root_8_0_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix400)
            · exact ok_root_8_0_0_b18
            · exact ok_root_8_0_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_8_0_0_b20
            · exact ok_root_8_0_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_0_b22
            · exact ok_root_8_0_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
            · exact ok_root_8_0_0_b24
            · exact ok_root_8_0_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix532)
            · exact ok_root_8_0_0_b26
            · exact ok_root_8_0_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix533)
            · exact ok_root_8_0_0_b28
            · exact ok_root_8_0_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
            · exact ok_root_8_0_0_b30
            · exact ok_root_8_0_0_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
