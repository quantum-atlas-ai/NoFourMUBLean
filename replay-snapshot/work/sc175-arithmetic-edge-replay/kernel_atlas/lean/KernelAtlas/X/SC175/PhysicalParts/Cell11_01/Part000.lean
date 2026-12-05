import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_1.v).add v.v) T1_11 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 1025616172245708798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1273076141852913046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix3 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1705201803989716046, 1390121368971902702, 0, 0, 7645858627107902, 0, 0, 0, 7558808221137642, 7480102928337626] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix13 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2090941749923936990, 0, 0, 0, 13, 1255061743738075826, 1061736812948011346, 1921233848968075370, 1984574514695722370, 5, 241427135695158350, 529799094810442258, 1443088049796806826, 0, 5, 0, 1071052407439357610, 2237075633144328646, 719135726628763770, 5, 5652026012110514, 0, 7855837157612154, 1052074305999694306, 0, 927332511686301226, 8660027068922210, 5, 1426633937017365914, 6708227687897622, 7364530496944794, 21, 6360686204508914, 0, 5, 7957854358485514, 5, 599956546092267682, 5, 7453125887441538, 5, 5, 0, 21, 5442173989792338, 7635994660411666, 0, 7948938476116186, 8046553738073930, 21, 21, 0, 1017360524497528474, 2084185870917461002, 2120540123085295958, 1165944736381400194, 5, 8818802606937986, 350952284617700842, 5, 5, 1310041723451208278, 1643018803212186054, 1124947431302099078, 0, 1228669068029167258, 981446077145199614, 21, 21, 21, 8519444790785818, 8766361291437170, 21, 21, 0, 21, 701925690605302702, 21, 7532205361863098, 7691114194262274, 21, 7471122420365754, 0, 5, 5, 8125357366343866, 377359297354397562, 5, 911184598950475490, 5, 5, 5, 223740462958082410, 5, 5, 5, 5, 818101308350264418, 0, 21, 21, 5807482022438986, 262983508866102830, 21, 21, 21, 21, 21, 7101810363832682, 475652118955423754, 21, 5, 0, 21, 701368125563598258, 21, 21, 412935885470341474, 21, 5, 21, 25809310818760546, 21, 21, 0, 7568467502347890, 0, 0, 21, 21, 21, 21, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix147 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([5062115250970418, 6442006945737290, 0, 211677315647724322, 0, 5, 0, 5, 0, 2199929261680996830, 0, 9, 1612998069668804294, 4844692944361122, 2413936318883230694, 5, 7020702850299874, 0, 1767360410089943474, 2443670943423418374, 0, 9, 2453349099604148342, 1471393518581769434, 721984994594477210, 591706305350070778, 447340605021644418, 251041658788791174, 2767111574700646558, 0, 2164869626376998918, 404441963157254358, 2613576432138076166, 2506070968966569990, 7802813056218186, 0, 5, 5, 5, 5, 2074024754045333510, 0, 532082126158296530, 883939323924182078, 6432421656807578, 6960804049638794, 3055131658856935430, 2640040164486041606, 5, 21, 738927149016151930, 1668323052636599450, 312520568500909970, 5, 0, 1903239639456543182, 637790378077975602, 1043263933512676278, 2460692379258744838, 5, 826432019520026178, 2766435304859119622, 2396239000537493510, 2361384549896916998, 5, 7223485113488834, 7505578188247814, 1316821059470618734, 1758666850213244934, 0, 1042991753797103622, 0, 402871991106406682, 5764288147073426, 0, 6766905329223482, 7013762102519058, 21, 1685668324582646726, 1496843252469915654, 6143667095831778, 6213283269388282, 6028852982928746, 21, 1423145333406008270, 1171568946322870278, 5383156943603098, 21, 21, 6168530797139050, 6538550467604766, 0, 7269419343405806, 7005733391709378, 21, 1478899805566685190, 249259284643939310, 6617551716837754, 6723387978139818, 0, 7005132783380314, 7057953383766802, 7040205963397610] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix250 = some suffix268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([373807435210337310, 2323865143503310454, 2251807644705041686, 1612296296988363378, 2405906354123730494, 2431952375836168166, 3046169253630823338, 2729188748200005702, 2532213232545853446, 1, 1999605771824546834, 1702597363315601414, 0, 1, 5145293408847394, 131633531715207870, 1389039056916783110, 6794190420961826] ++ tail) = some tail from by
      intro tail
      rfl) suffix268
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix268 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3008411613014945166, 2828268083194433238, 2604108181322673590, 2981434364126654462, 3315149534822149878, 4427958984481587198, 3000710838733802838, 3424392199794830106, 4509095149700869486, 3787533826303838578, 9, 3825907071432886058, 3877754537937379982, 3387769146378215430, 3553346457805653178, 3598488686245027894, 3045993257749364742, 2884330138338852870, 2739389194952179718, 3107490936350204862, 3063044840890957830, 2983004800157057030, 2838094492788981766] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix291 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 4283431247465930750, 0, 0, 4607884293888454414, 4033027349933988258, 4607892801169225538, 4057750362975257794, 3474679377703634914, 3827433288137293830, 3309551995378005434, 3379582092192065634, 3942304224198042398, 3262895849190653958, 0, 0, 3878804352229132402, 4067991962464167018, 3735325192588902406, 0, 3833389624367955974, 4012716019898966174, 3136549301017190406, 3217244869124554758, 0, 3706471080779965358, 17, 3262087711341068294, 3189199443868918542, 3315379288011964422, 2954405333481194618, 0, 4301717588721604010, 4347027655330942982, 0, 0, 2657131418935150626] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_1.v).add T3_8.v).add v.v) T1_11 T2_1 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix330 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix330 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix330 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3618214464353998746] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix331 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([3344417984596029274, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix334 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix335 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix337 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 1535670302748785950] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix339 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([4213497551468924934, 0, 3380130210562351110, 4249745879808008198, 0, 4608741050666009278, 4609893024694243982, 3434023217280423914] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_8.v).add T4_9.v).add v.v) T1_11 T2_1 T3_8 T4_9 v

theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_2 ([3271785972120660346] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_3 ([4077913057744213938] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_4 ([4015146031531430678] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix350 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_5 ([0, 4257602424057565190, 4607929440911196334, 4140254060789895718, 4607217507739423390, 4608698012280575274, 3861039322744493882, 3483616254354685958, 0, 3555339355803721734, 3473984892996321286, 3951673302931808262, 3519495432098430982, 3888280694129500166, 1, 1, 1, 3110028333708886022, 4248268961476648966, 3389048796706201606, 3708567846973583366, 0, 3387977541939855366, 3474187620773654534, 3842687439424753670, 2964621859875722386, 1, 2902924693366587398, 2920754597109989382, 2632358010638602246, 4292624321921400838, 3271744650198384646, 3118323947776540678, 4330644167287181318, 0, 21, 4608917803755278390, 4609277661758829586, 3511102825052798982, 3353398283482038278, 3799614608228098054, 21, 3753954123240841222, 4438763977276645382, 3690878405655401414, 0, 3590964499751900186, 5, 3298634512577074986, 3137138391410896902, 2578472663504655198, 3182393886374892174, 4608034071611290214, 3563287670450820586, 4608477509728695786, 3627634187698544646, 3379620571632562366, 4195333258844180646, 3199766247352833186, 3789183489251778566, 3915266833327005702, 3932731836506677254, 4608933914304291278, 4492017066936775206, 4608407192868696646] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.l T4_9.l T5_6.l suffix416 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.l T4_9.l T5_6.l ([4201866773192033626] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_8_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.l T4_9.l T5_6.r suffix417 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.l T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_8_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.l T4_9.r T5_6.l suffix417 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.l T4_9.r T5_6.l ([3598384217695291210] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_8_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.l T4_9.r T5_6.r suffix418 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.l T4_9.r T5_6.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_8_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.r T4_9.l T5_6.l suffix419 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.r T4_9.l T5_6.l ([0, 4409031569970817554, 3877606778931891206] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_8_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.r T4_9.l T5_6.r suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_8_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.r T4_9.r T5_6.l suffix422 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_8.r T4_9.r T5_6.l ([4291938586020182474] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_8_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.r T4_9.r T5_6.r suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_8.r T4_9.r T5_6.r ([3562355247971805914] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_8_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.l T4_9.l T5_6.l suffix424 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.l T4_9.l T5_6.l ([0, 4230061546038755334, 4607225197311276030, 4157340890972848134, 3823564258196211154, 4608363356215976286, 4607514824018327106, 4607594965510373774, 4607673910134302050, 1, 3816231688517947398, 3100625756500525062, 3527571193125978118, 3564724314385833990, 4455636723798994950, 0, 447, 447, 447, 447, 447, 447, 403, 403, 447, 447, 447, 447, 447, 447, 403, 403, 447, 447, 447, 403, 3718109412425932806, 403, 403, 403, 447, 447, 447, 447, 447, 403, 403, 0, 447, 447, 447, 447, 447, 447, 403, 447, 447, 447, 447, 447, 323, 323, 403, 447, 447, 447, 447, 447, 447, 447, 403, 403, 447, 447, 447, 447, 447, 447, 403, 403, 4607646681337995926, 4273923048633853714, 1, 4049710913005096966, 4608591092495544670, 3771414977284956166, 4607936737307758822] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.l T4_9.l T5_6.r suffix511 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.l T4_9.l T5_6.r ([0, 3413736468209502610, 3544340642461887194, 3643420727466980594, 4130608243439097434, 0, 447, 447, 447, 447, 3472440557281828318, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 3526325414780726726, 447, 447, 447, 447, 447, 447, 447, 3161833800949955354, 4327966149124257434] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_8_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.l T4_9.r T5_6.l suffix545 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.l T4_9.r T5_6.l ([0, 3472644746933453534, 3224585877600593762, 2837839509789386146, 2765227761186867378, 3742737579331474570, 3341679330389068034, 2891917889764816722, 2819262160621849154, 2857185734867853318, 2937288136954323390, 2460579478679707838, 2306880946463851706, 0, 447, 403, 447, 447, 403, 403, 403, 403, 447, 447, 447, 447, 403, 403, 403, 403, 403, 403, 2326236183426633734, 403, 403, 403, 403, 403, 447, 403, 447, 403, 403, 403, 403, 403, 0, 447, 447, 447, 447, 403, 403, 403, 403, 447, 447, 447, 447, 403, 403, 403, 403, 403, 447, 403, 447, 403, 403, 403, 403, 403, 447, 403, 447, 403, 403, 403, 403, 2496652256347681366, 2243540280937981226, 3949665092146061918, 17, 4165837496302404666, 3634412520407713858, 3481290902906898058, 17, 3253229363606470662, 3832817921045413894, 3045615983551700998, 3089662856839185142, 3599883175072825350, 4228887976742404550, 3396602266211315718, 3278629168691537114] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_8_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.l T4_9.r T5_6.r suffix640 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.l T4_9.r T5_6.r ([0, 17, 3071463060114934610, 2702168157415197650, 2765474050920154866, 2207256396122982474, 0, 447, 447, 447, 13, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 403, 17, 447, 447, 447, 447, 403, 447, 403, 447, 2702168164928195578, 0, 13, 447, 13, 447, 447, 447, 447, 17, 17, 447, 403, 447, 447, 13, 2215779723628317814, 17, 17, 0, 403, 17, 403, 447, 447, 403, 447, 403, 447, 403, 403, 17, 2945362305742817546, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_8_9_6_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix712 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l ([4608644152428315658] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_8_9_6_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix713 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r ([4607874836607506514] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_8_9_6_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix714 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l ([0, 4075765597211961858, 3607390938921282758, 1063, 1063, 4609018943931651362, 403, 403, 1063, 1063, 403, 403, 403, 403, 403, 403, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_8_9_6_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix731 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r ([0, 3940656383014071606, 3386714427979116046, 3260613578073681606, 1063, 3458771961753218766, 3314656730526592854, 4526123879289371450, 3958670695381204318, 403, 3377707151171989046, 1063, 3976781713399463382, 403, 3440757468503109358, 3751505370840386822, 21, 4607566166300875154, 4382008364745882694, 403, 403, 1063, 4490094558091754710, 403, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_9_6_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix756 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_8_9_6_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix757 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r ([4608278821013174890] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_8_9_6_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix758 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l ([0, 1063, 1063, 1063, 1063, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_8_9_6_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix764 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r ([0, 1063, 1063, 1063, 1063, 1063, 1063, 1063, 1063, 1063, 403, 1063, 1063, 1063] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_8_9_6_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix778 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l ([0, 323, 1063, 323, 323, 323, 323, 323, 323, 323, 323, 323, 21, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_8_9_6_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix793 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 4608669101726774586, 4608066912285300834, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_8_9_6_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix818 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l ([0, 4609599224602215110, 403, 403, 403, 1063, 323, 403, 403, 447, 323, 403, 403, 323, 323, 403, 323, 403, 403, 403, 403, 1063, 403, 403, 403, 3344715246662836230, 403, 403, 403, 1063, 323, 403, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_8_9_6_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix851 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r ([0, 323, 323, 403, 403, 323, 323, 403, 403, 323, 323, 323, 323, 323, 323, 323, 323, 403, 447, 403, 403, 403, 1063, 403, 403, 323, 323, 403, 403, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_8_9_6_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix884 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l ([4610032557137756382] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_8_9_6_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix885 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_8_9_6_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix901 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l ([0, 1063, 323, 1063, 403, 1063, 1063, 1063, 323, 323, 1063, 323, 323, 1063, 323, 1063, 403, 403, 1063, 1063, 1063, 323, 403, 403, 323, 1063, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_8_9_6_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix928 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r ([0, 323, 19, 403, 19, 323, 19, 1063, 19, 323, 19, 323, 19, 323, 19, 19, 19, 1063, 323, 403, 403, 1063, 1063, 403, 19, 323, 323, 323, 19, 323, 19, 323, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_8_9_6_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix961 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_8_9_6_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix961 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_8_9_6_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix961 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l ([4607980245577204994] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_8_9_6_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix962 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r ([4607215242192914610] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_8_9_6_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix963 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_8_9_6_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix963 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_8_9_6_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix963 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_8_9_6_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix964 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r ([4607654411088054898] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_8_9_6_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix965 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l ([4564407454786654214] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_8_9_6_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r ([4608792693864747974] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_8_9_6_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix967 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l ([4365924522346995718] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_8_9_6_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix968 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r ([0, 403, 4607935074145187946, 403, 403, 403, 4608005279638681818, 403, 403, 403, 447, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 4410642522280007122, 403, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_8_9_6_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_8_9_6_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r ([4473948003626374682] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_8_9_6_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix997 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l ([4609337846747562606] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_8_9_6_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix998 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_11.l.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r ([0, 1063, 403, 403, 403, 403, 403, 323, 403, 403, 1063, 323, 403, 403, 403, 21, 403, 403, 403, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_8_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_8.r T4_9.l T5_6.l suffix711 = some suffix1018 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_1.r T3_8.r T4_9.l T5_6.l suffix712 = some suffix1018
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_8_9_6_b12_b0
            · exact ok_root_8_9_6_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_8_9_6_b12_b2
            · exact ok_root_8_9_6_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
            · exact ok_root_8_9_6_b12_b4
            · exact ok_root_8_9_6_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_8_9_6_b12_b6
            · exact ok_root_8_9_6_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
            · exact ok_root_8_9_6_b12_b8
            · exact ok_root_8_9_6_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_8_9_6_b12_b10
            · exact ok_root_8_9_6_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
            · exact ok_root_8_9_6_b12_b12
            · exact ok_root_8_9_6_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
            · exact ok_root_8_9_6_b12_b14
            · exact ok_root_8_9_6_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_8_9_6_b12_b16
            · exact ok_root_8_9_6_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_8_9_6_b12_b18
            · exact ok_root_8_9_6_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
            · exact ok_root_8_9_6_b12_b20
            · exact ok_root_8_9_6_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_8_9_6_b12_b22
            · exact ok_root_8_9_6_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_8_9_6_b12_b24
            · exact ok_root_8_9_6_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix968)
            · exact ok_root_8_9_6_b12_b26
            · exact ok_root_8_9_6_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_8_9_6_b12_b28
            · exact ok_root_8_9_6_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_8_9_6_b12_b30
            · exact ok_root_8_9_6_b12_b31

theorem ok_root_8_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.r T4_9.l T5_6.r suffix1018 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_8.r T4_9.l T5_6.r ([0, 3869258521404152594, 3751506005908450422, 3733922194941046158, 4031875896015714394, 3342794787608853210, 0, 447, 3459035225616604678, 447, 3143581517086412574, 323, 3432127891162283558, 3341748593704455942, 3125690177979846462, 323, 323, 323, 447, 323, 323, 19, 19, 4409029867811339366, 3949724716515114382, 447, 3571361333652758062, 4418133678018493638, 3922826160973962670, 403, 3625404434582904486, 323, 447, 403, 447, 323, 323, 323, 447, 3162141264773630982, 3897145606618438162, 9, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1063, 3895936410115759558, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 3117474309269728462, 4030728410323921706, 4382008682631662822, 4608084942348253106, 0, 4607381246115158826, 403, 3895620008775245126, 4607477848494431090, 403, 3976684673118289318, 447, 4607416361642081074, 403, 447, 4608057970213714122, 4607495380425243522, 403, 4373000942052383926, 403, 403, 4607231764140481362, 4608233660410132506, 403, 4607337154039610250, 3949663547758656426, 4608396542082988386, 0, 4607574459446860730, 403, 4066756510921113110, 1063, 1063, 19, 323, 4589586397559520210, 403, 19, 323, 19, 19, 19, 403, 1063, 4563281123932526706, 403, 4607451331441826746, 1063, 403, 4607574304928685042, 4022019684805557478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_8_9_6_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.l suffix1145 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.l ([4058024643213137666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_8_9_6_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.r suffix1146 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_6.l.r ([4607612857390708986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_8_9_6_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.l suffix1147 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.l ([2856267015499290906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_8_9_6_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.r suffix1148 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_6.l.r ([2855414102942514178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_8_9_6_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.l suffix1149 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.l ([3590577268860131762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_8_9_6_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.r suffix1150 = some suffix1151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.l T5_6.l.r ([3823564309750365726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1151
  | decide +kernel

theorem ok_root_8_9_6_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.l suffix1151 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.l ([2712700990397618754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_8_9_6_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.r suffix1152 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_6.l.r.v) T1_11.l.l T2_1.r.l T3_8.r.r T4_9.r.r T5_6.l.r ([2810861582563679574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel

theorem ok_root_8_9_6_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_6.l.l suffix1153 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_6.l.l.v) T1_11.l.l T2_1.r.r T3_8.r.l T4_9.r.l T5_6.l.l ([0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_01
