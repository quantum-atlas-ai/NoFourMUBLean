import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_9.v).add v.v) T1_2 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([5, 2064832546339822394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 0, 6864473738894258, 6539103903341482, 6741242395249306] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 21, 6749604206766714, 7031165149694426, 21, 7128025168144874, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix16 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([566994853276162626, 0, 8416540019247770, 531422928789871290, 0, 8478622861413290, 837474755761150874, 2660416149824477378, 0, 0, 5, 5, 0, 0, 3889421235620780658, 0, 4373766016954538826, 3580368776474101010, 0, 3968731209199250090, 0, 3688454437935048954, 0, 21, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix42 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 17, 0, 386965639864289786, 909725613786843490, 0, 0, 0, 1877998778825677082, 2571193193836059026, 3002645500546521210, 3716837132585668758, 2814131148538517682, 3020866220837574786, 3371719789025171770, 0, 0, 3547490711627217442, 0, 4609241631605012306, 4150596363035350546, 3333595198732001286, 3199335615952805894, 0, 3852803100752070442, 0, 4608468799779348646, 0, 4201935731421347846, 0, 8444150808692946, 1165375900454586754] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix74 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2751064739372483574, 2750615992599340682, 3110811517912696506, 17, 3192637456719266834, 3391032520672810346, 2884039635768778758, 3036836559407194118, 1, 3526510351432957958, 3581432734928977926, 3107490446208656666, 2431951033740179042, 5, 2064208700100309854, 2217630223321526654] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix90 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3483721537992198242, 4608751069821199890, 1044832442884847114, 2660710326956001026, 3092682254798497442, 0, 4609877497975267606, 17, 2742223532014523578, 3108656049182990342, 3098483324544545534, 3598619914031091718, 2666137922540107634, 2927346649446856186, 5, 2486091199618742506, 2639213707275532218, 0, 2235802804271929610] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix109 = some suffix295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 9, 4006094942503569058, 3788690793266469306, 3475346368945383658, 4383807251416225786, 9, 9, 9, 3425024960146795114, 3137700049001088930, 0, 0, 9, 0, 4608016682930578514, 17, 4607404804903269742, 4221212966548064666, 3877606997379976222, 0, 4608148151153388090, 3931649830247286466, 9, 4580168643132820458, 3652426816072509706, 4607480344595779742, 0, 3082154332178540402, 3359693445968585754, 9, 3459221863419554250, 3796542411759724194, 0, 21, 21, 8625799652428082, 1905018712666667282, 3111025007853336706, 0, 4565200565187462170, 3953408411230672954, 0, 4609927389569459906, 9, 0, 4151207194351291162, 9, 4169174472775778814, 3511995123018913346, 4555168067310580510, 4593016994834518022, 9, 9, 0, 9, 4277905972214466642, 9, 9, 9, 3899269966161397354, 0, 4608997086902485486, 0, 21, 4609129344811821066, 0, 4609163121613236394, 21, 4285634280531377406, 4608416287164144194, 4598182849656465322, 4051254472023179270, 0, 4410415907657785350, 21, 3798885020746784774, 3878824816385933318, 3853262467642114054, 4213454683653621010, 0, 9, 4609524481820763530, 4607585692952904174, 4609998595798222178, 21, 9, 4608452359542319210, 4214267059536841306, 4609339696366901114, 3191304779908412262, 3441875145364267014, 4610584127805604102, 4113618660820787206, 9, 3280533176453678522, 9, 4609753850521961478, 4607955544783561350, 0, 4610592246312305230, 21, 4395035421207504754, 4610113572156097634, 4609287650742255646, 0, 8397522827733218, 378298303666804898, 1967787169585420402, 0, 0, 3179547962409211162, 3300272116615566722, 2585073257475476082, 2693159734331152834, 0, 1874749818803059186, 2278828732374895290, 1882511939027758118, 0, 0, 0, 0, 411450046031067530, 6600537729304882, 0, 1909533971237423658, 1414138433376635346, 17, 17, 1837475901132852170, 2287836052659415914, 0, 671043768525798378, 4951069129333554, 6124496808860386, 17, 1161935699413642438, 49546187886370446, 941260772261956362, 1738396691945516086, 842180056853474734, 1161935811040914494, 0, 653030612141238682, 131070581232650546, 2116699456045108058, 1531231324199422970, 1148425596575534126, 2107692291053669242, 1855490991273896866, 0, 5650272792578586, 6397261809629738, 6046045514205594, 607993151657135390, 5187645268135190, 4616578253753678, 21, 103952225485408890, 6221794821519962, 5620366892714402, 1342080156887305318, 58553962557312566, 806152089269701822, 5205718439840966, 626007653187226750, 175647698847550782, 1675346867017911526, 1801448336169045046, 364800071908412998, 1076367967034158018, 4960084592102386, 0, 5100378743103086, 6089785142258674, 671044269682138982, 5628440760511806, 0, 0, 5163151277698018, 6054944744541018, 5686054239284382, 0, 6309893659470738] ++ tail) = some tail from by
      intro tail
      rfl) suffix295
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_8.v).add v.v) T1_2 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix295 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([3101981791179201098, 0, 4607960895195110130, 3190055099043630066, 0, 3371411914182888590, 9, 3662798692193623886, 0, 2839204873382131202, 0, 3090671879459961342, 2128313353539582938, 9, 2101723056390466622, 9, 0, 0, 3837072867404908570, 3062455135283669938, 0, 4607303160021781442, 17, 3931648352317598758, 17, 3483237495177088574, 3985692990543064026, 3518843607603408894, 3571361421635144690, 3188555797082638770, 0, 17, 17, 0, 3071462198409204486, 2603087227226487018, 0, 2927919385110272146, 3810052866357663298, 2440958232005048858, 17, 3225591752940374678, 2990398601553136242, 2954794580324228546, 2558052436864854738, 1352746288529012258, 1918542106418926310, 987435457962833762, 1702368817867846938, 9, 1559265814076758010, 2171692222699797086, 1085842495939000562, 0, 17, 17, 1972584872810432122, 0, 2161734480571972298, 17, 1766776948109783038, 2769720403586866366, 17, 698690227601930402, 17, 348707041855528102, 743102517196913154, 806152371426318986, 0, 17, 0, 6759126470442334, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_8.v).add T4_1.v).add v.v) T1_2 T2_9 T3_8 T4_1 v

theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix368 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_0 ([2750441536745412994] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix369 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_1 ([0, 4446411834453469598, 0, 4538524519175531686, 4295281761913891458, 3880449218868849670, 9, 3637980927719182054, 3254123415659432722, 3228117765729900530, 0, 4609970820036965342, 4403033902158349538, 3726623144961849010, 3826168530012112570, 2957300960877081078, 4412573505023283206, 2524356799302202394, 3727379609054106470, 3664575504564815154, 0, 3227031450116232666, 13, 3021032180142827946, 0, 9, 3960345303054973286, 3701787571754527346, 4440043461883693362, 3460093209655376854, 3781853812258605482, 9, 3426549965593963442, 2705604889955953798, 3593446197078764814, 9, 3068910336825358094, 3048511462506514634, 3530361373838722786, 2129460831361927690, 0, 1103, 1103, 1103, 1103, 1103, 3066867968046352818, 3530448278475823066, 9, 9, 2030004043214564098, 9, 2733022183057304298, 3255491206996470042, 0, 4295629207689103426, 3817812241103513810, 3863477157059046266, 4521521671825417666, 3818203666832410426, 3584571652183976402, 3719969035977091794, 0, 3056202526139116490, 3407632831317461482, 2678705711644732982, 3363357695961607358, 1606369837011958410, 3002704688529180906, 2713981731839224194, 1705806116277783574, 2652211673303641174, 2453718532121849006, 0, 3416921505641302058, 3345580792131644106, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.l T4_1.l T5_2.l suffix447 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.l T4_1.l T5_2.l ([0, 4608049769143690594, 4607609329345070818] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.l T4_1.l T5_2.r suffix450 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.l T4_1.l T5_2.r ([3670440476779136690] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.l T4_1.r T5_2.l suffix451 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.l T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.l T4_1.r T5_2.r suffix451 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.l T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.r T4_1.l T5_2.l suffix451 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.r T4_1.l T5_2.l ([3949951549851961786] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_8_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.r T4_1.l T5_2.r suffix452 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_8_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.r T4_1.r T5_2.l suffix452 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.r T4_1.r T5_2.r suffix452 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.l T4_1.l T5_2.l suffix452 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.l T4_1.l T5_2.l ([0, 4608234978879691118, 4607347065282283226, 4609513896784660666, 21, 4607658049034611706, 4336972371699779602, 4492235082099452306, 4608207978822354866, 4609769647092113078, 4608094843649661690, 4610182544733387886, 21, 4609496208594902998, 4607707309245545478, 4601042751709781270, 4608810596275206834] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.l T4_1.l T5_2.r suffix469 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.l T4_1.l T5_2.r ([0, 4327966245838051362, 21, 4021721170676164826, 4607786612465195162] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.l T4_1.r T5_2.l suffix474 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.l T4_1.r T5_2.l ([4609540070256634266] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.l T4_1.r T5_2.r suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.l T4_1.r T5_2.r ([4608129883074820098] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.r T4_1.l T5_2.l suffix476 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.r T4_1.l T5_2.l ([0, 4193919985617021810, 4003705698777811234, 4212879962758434670, 4607266908164504910, 4042323719561063518, 4608625311772040082] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.r T4_1.l T5_2.r suffix483 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.r T4_1.l T5_2.r ([0, 17, 4607548688758938002] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.r T4_1.r T5_2.l suffix486 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.r T4_1.r T5_2.l ([3600610316869544498] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.r T4_1.r T5_2.r suffix487 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.r T4_1.r T5_2.r ([4607688837828565650] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.l T4_1.l T5_2.l suffix488 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.l T4_1.l T5_2.l ([0, 4607733663830028342, 3886613336945205526, 4608977602271846918, 4580852984717754374, 4264914112220541662, 3508310667589968782, 4608625046052103054, 4562424680570790278, 3054824027554598918, 3090101154566164486, 3825589564444893190, 3590664156802048006, 2828882841180303494, 2945361324029546686, 3960213060097134598, 3671196486297550854] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.l T4_1.l T5_2.r suffix505 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.l T4_1.l T5_2.r ([3958671170893267366] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.l T4_1.r T5_2.l suffix506 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.l T4_1.r T5_2.l ([4429431553590763526] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.l T4_1.r T5_2.r suffix507 = some suffix508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.l T4_1.r T5_2.r ([3906188654760378374] ++ tail) = some tail from by
      intro tail
      rfl) suffix508
  | decide +kernel

theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.r T4_1.l T5_2.l suffix508 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.r T4_1.l T5_2.l ([3868596683075876410] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_8_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.r T4_1.l T5_2.r suffix509 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.r T4_1.l T5_2.r ([3251605556924466746] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.r T4_1.r T5_2.l suffix510 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.r T4_1.r T5_2.l ([3573439185810212290] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.r T4_1.r T5_2.r suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.r T4_1.r T5_2.r ([4607451438194364686] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_8_1_2_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.l suffix513 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.l ([4608024279990585178] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_1_2_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.r suffix514 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.r ([4607598409047414142] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_8_1_2_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.l suffix515 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.l ([0, 1499, 21, 21, 21, 1499, 21, 21, 4608670054579754610, 1499, 21, 21, 4609106027632920278, 21, 21, 21, 4608920880250111930, 1499, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_8_1_2_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.r suffix535 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.r ([0, 1499, 1499, 21, 21, 1499, 1499, 1499] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_8_1_2_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.l suffix543 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.l ([0, 4607895504548399462, 1499, 1103, 4548641486806788770, 1103, 1499, 1103, 1103, 1103, 1103, 1103, 1103, 1499, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_8_1_2_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.r suffix567 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.r ([0, 1499, 17, 17, 1499, 21, 17, 4607271579555953102, 17, 1499, 3589463302098698910, 4062253595020064678, 17, 1499, 1499, 1103, 17, 1103, 1499] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_8_1_2_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.l suffix586 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.l ([0, 1499, 4493167467296561874, 1499, 21, 1103, 4609276110986770626, 21, 4608392458084710250, 1499, 4609654239832295162, 21, 1103, 1103, 4528483781888485194, 4608854053841405298, 1103, 1499, 4520303414328883642, 1499, 1103, 1103, 1103, 1499] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_8_1_2_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.r suffix610 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.r ([0, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_8_1_2_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.l suffix631 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.l ([4032236870835964438] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_8_1_2_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.r suffix632 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.r ([0, 4608095024181258330, 21, 21, 4607536852850264402, 3994699736599315658, 4608130198672722098, 21, 9, 4609980737041751286, 21, 4594167057286912786, 4607417880400451714, 4608284331786246690, 4608051566448687334, 2873753955684165066, 4608284890006701702, 4608034515307369886, 4458751480088901614, 4445060722663900830, 4608007456690939766, 4607761531619628638, 9, 9, 4608183337399260978, 3972943361256012150, 2999405656141907634, 91, 4607915763471230906] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_8_1_2_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.l suffix661 = some suffix685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.l ([0, 21, 21, 4431141815936556614, 21, 21, 21, 9, 4611215552453590886, 21, 9, 4609027403961071406, 21, 21, 9, 4608851099924248602, 4485325748986969406, 21, 9, 21, 9, 9, 9, 4611444250813521542] ++ tail) = some tail from by
      intro tail
      rfl) suffix685
  | decide +kernel

theorem ok_root_8_1_2_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.r suffix685 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 1499, 1499, 1499, 1499, 4608935586158090106, 21, 21, 21, 4608759325079271526, 4608469398021973850, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_8_1_2_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.l suffix707 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.l ([0, 1103, 4521800418878237890, 3998901915957854158, 4608067805335153518, 1103, 1103, 1103, 1103, 9, 91, 9, 91, 1103, 91, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_8_1_2_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.r suffix740 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.r ([0, 4526124197418449618, 17, 4607835151721187822, 4607601826304452018, 4075763835639618554, 17, 91, 4607478509354468890, 91, 91, 91, 91, 91, 91, 91, 91, 4152325883336960350, 4053247040068413410, 91, 1499, 91, 17, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_8_1_2_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.l suffix773 = some suffix803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.l ([0, 4268739550870363558, 4610164480906148762, 4340550854844701774, 21, 1103, 4592035553016912810, 4565057935935888090, 3927064250048585726, 91, 4556776413398777182, 3926923375414935462, 91, 4394479701272698102, 1103, 1499, 4304882697132227766, 1499, 1103, 1103, 1103, 1103, 9, 91, 3918127488299515678, 4521196216457092670, 1103, 91, 1103, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix803
  | decide +kernel

theorem ok_root_8_1_2_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.r suffix803 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.r ([0, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 91, 91, 21, 21, 91, 91, 91, 91, 1499, 1499, 1499, 1499, 91, 91, 1499, 1499, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_8_1_2_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.l suffix835 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.l ([0, 2758122987088507126, 4180142965273916530, 9, 2794241156584567022, 1103, 3639632488860481094, 3883569330960344802, 4405380395403515234, 9, 3622115043883086974] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_8_1_2_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.r suffix846 = some suffix847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.r ([4368534824965632438] ++ tail) = some tail from by
      intro tail
      rfl) suffix847
  | decide +kernel

theorem ok_root_8_1_2_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.l suffix847 = some suffix848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.l ([4609000612019237826] ++ tail) = some tail from by
      intro tail
      rfl) suffix848
  | decide +kernel

theorem ok_root_8_1_2_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.r suffix848 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.r ([4608381235569214106] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_8_1_2_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.l suffix849 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_8_1_2_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.r suffix871 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.r ([0, 2918339795437396062, 1103, 17, 3594024755717469754, 17, 1499, 1499, 1103, 17, 1103, 1499, 2080855544980451334, 1103, 608496112893948454, 3549512101259113586, 2071663859708784670, 1103, 1103, 2026627734577623278] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_8_1_2_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.l suffix891 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.l ([0, 1103, 4540491658076091578, 4609627954666366258, 4608687314755633846, 1103, 1103, 1103, 4608546362703495974, 1103, 1103, 4609236985678501582, 1499, 1103, 1103, 1103, 1103, 1103, 3757230841881687074, 4609584111741632918, 4158081615582863366, 1103, 1103, 1103, 1103, 1103, 1103, 4393218336704427262, 4608907819423085518, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_8_1_2_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.r suffix924 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.r ([0, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1103, 1499, 1499, 1499, 2945836193078452230, 2990670016810852358, 3761286071424794630, 3562881732307206150, 1103, 2954465263697592366, 3707128415118614654, 3499769687580254358, 1499, 1499, 1499, 1499, 1103, 1499, 1103, 1499] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_8_1_2_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.l suffix957 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.l ([0, 9, 9, 9, 9, 3906013223730788162, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_8_1_2_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.r suffix970 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.r ([0, 2757509187946918694, 4607872448563069898, 3806028970650478190, 4066758903444276486, 4427806829131793858, 4607529087524553842, 9, 2946137005503235250, 9, 3846438999382857390, 3928430736812132246, 4459205303512544786, 9, 213327242904565154, 3788551125225456758, 4323715071193133626, 9, 9, 3797457946798793918] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_1_2_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.l suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.l ([4037677241485326002] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_1_2_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.r suffix991 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.r ([0, 4608742278245549278, 4608443537906922530, 21, 21, 1499, 1499, 1499, 1499, 9, 4608641767420302626, 4610794250782022442, 21, 4505234171670857474, 4608425954012866010, 4609256300027492006, 4608913596407870918, 3073614082095853574, 4608369414917165578, 4609823043766215542, 4374119097183305734, 4428404941982495642, 4608092028875498078, 1039, 1039, 9, 3045924282420625990, 9, 4609418878828840034, 3910948489045611958, 4423796609576842226, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_8_1_2_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.l suffix1024 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_8_1_2_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.r suffix1056 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.r ([0, 3728992448660076462, 3688455942463420010, 1499, 1499, 1103, 3337174665091569598, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 141084931139704210, 788596126113338022, 1103, 4044240673400783742, 1103, 725361013536101070, 1103, 1103, 7014570878605634, 348118572703839706, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_8_1_2_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.l suffix1089 = some suffix1122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.l ([0, 1103, 1103, 4062242607706586430, 1499, 1103, 1103, 1103, 1103, 1103, 91, 9, 4591513690916088038, 1103, 91, 1103, 91, 1103, 1103, 1103, 4568780278695576910, 1103, 1103, 1103, 1103, 1103, 1103, 9, 3979196099199723350, 1103, 91, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1122
  | decide +kernel

theorem ok_root_8_1_2_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.r suffix1122 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.r ([0, 1499, 1499, 1499, 1499, 91, 91, 1103, 1499, 91, 91, 91, 91, 91, 91, 91, 91, 1499, 1499, 1039, 1039, 1103, 1103, 1039, 1039, 91, 91, 1039, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_8_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.l T4_1.l T5_2.l suffix512 = some suffix1155 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_8.l T4_1.l T5_2.l suffix513 = some suffix1155
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_8_1_2_b24_b0
            · exact ok_root_8_1_2_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix535)
            · exact ok_root_8_1_2_b24_b2
            · exact ok_root_8_1_2_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
            · exact ok_root_8_1_2_b24_b4
            · exact ok_root_8_1_2_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
            · exact ok_root_8_1_2_b24_b6
            · exact ok_root_8_1_2_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_8_1_2_b24_b8
            · exact ok_root_8_1_2_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
            · exact ok_root_8_1_2_b24_b10
            · exact ok_root_8_1_2_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
            · exact ok_root_8_1_2_b24_b12
            · exact ok_root_8_1_2_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
            · exact ok_root_8_1_2_b24_b14
            · exact ok_root_8_1_2_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_8_1_2_b24_b16
            · exact ok_root_8_1_2_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
            · exact ok_root_8_1_2_b24_b18
            · exact ok_root_8_1_2_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
            · exact ok_root_8_1_2_b24_b20
            · exact ok_root_8_1_2_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
            · exact ok_root_8_1_2_b24_b22
            · exact ok_root_8_1_2_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
            · exact ok_root_8_1_2_b24_b24
            · exact ok_root_8_1_2_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_8_1_2_b24_b26
            · exact ok_root_8_1_2_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
            · exact ok_root_8_1_2_b24_b28
            · exact ok_root_8_1_2_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
            · exact ok_root_8_1_2_b24_b30
            · exact ok_root_8_1_2_b24_b31

theorem ok_root_8_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.l T4_1.l T5_2.r suffix1155 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.l T4_1.l T5_2.r ([0, 3616397797103862694, 4607321167355339150, 17, 4318958514901640030, 3868599633351083538, 4608372697600542170, 0, 21, 17, 17, 4607434984038209018, 17, 91, 17, 17, 3652426268359426814, 17, 17, 17, 91, 17, 91, 91, 17, 17, 0, 21, 21, 21, 91, 21, 21, 1499, 21, 1499, 1499, 17, 1499, 21, 91, 21, 21, 21, 91, 91, 91, 21, 4075764684510512410, 3179549170078572734, 3797218978315943942, 2855289717751784174, 3868616711270285318, 3797062248156222422, 4608232900274230014, 4102787025262600366, 0, 17, 2945361667835797990, 17, 2891318360638202502, 17, 2008613739186496342, 91, 3053448101791785606, 91, 17, 91, 91, 2161735903711686870, 17, 2116699795768791422, 17, 1013661758339437302, 3810278377540899938, 2305851091745341814, 959460233279222550, 91, 2260815000990728710, 2900325881394513002, 0, 1499, 3580395191617528174, 1499, 21, 1499, 3517318331245887982, 1499, 1499, 91, 3796541611154653702, 91, 4400384034167128670, 91, 91, 91, 91, 2990406529098375174, 3053448050562867294, 1039, 3598629440913047654, 1499, 2972383188517175550, 1039, 1499, 91, 3044441014349005014, 1039, 1039, 91, 91, 91, 91, 3697462771036603022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
