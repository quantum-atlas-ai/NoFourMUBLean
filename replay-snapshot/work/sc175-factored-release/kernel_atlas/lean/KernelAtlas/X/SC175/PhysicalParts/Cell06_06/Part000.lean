import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_6.v).add v.v) T1_6 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2804300015754511842, 13, 1652816952179659214, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 3290418866276057094, 0, 0, 4611234164380901518, 4187507633710777730, 3646141123071819782, 0, 3935132970625785862, 1, 4087554850183241734, 0, 4529932452697149446, 4611180783250453382, 3502105478225764358, 3952631991673896966, 4006929810114904070, 0, 0, 2327442313073201158, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix29 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 4511272700026557326, 4177417393624928262, 4609595523417149646, 0, 4150764733575730126, 3853526651572852202, 5, 4132416556255236102, 4168498078460301318, 4348580241980002662, 4168541689725588014, 4123189716474401510, 3825916600364569810, 5, 0, 0, 0, 4024373235549213770, 3862401987110769834, 3997553337921705554, 3574232668373522114, 3745474800911390602, 0, 2840524083985006598] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix56 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 5, 0, 5, 0, 0, 1, 0, 4088166967211327494, 0, 7618561806298090, 1381118552990083802, 0, 8045335728072866, 8371246470030722, 8081353382135490, 0, 719771105336858658, 396312600334824118, 1985080290371024098, 873431476575322118, 8308613318543354, 8696178467013590, 1062546054902493766, 1273793024139151178, 8941477068179186, 1777897115417806562, 0, 0, 252199649294508054, 8671164211905254, 1152471618151243782, 0, 0, 1292055401816555526, 2093387632157057030, 1778092789891072006, 2291291525757771782, 1152812777122136070, 2129679736675983366, 2336494304339910662, 2210551307355443206, 0, 2426263518222901254, 1715024699955929094, 2093194835118186502, 1, 0, 1391064474108059654, 1895264961280884742, 17, 2075224511713828870, 666319306054803462, 1607183972765728774, 1309938537392521222, 1931170887657373702, 1580162770163294214, 1823163824805535750, 45034084851515510, 1080474326515482630, 765284732636979206, 1517024697783500806, 1904395065487482886, 585465335702806694, 1580425832842010630, 17, 1931355339498946566, 1562288928921198598, 1814270854643490822, 135105888420135350, 981685096822095878, 567442922767040518, 1472199618956550150, 0, 2246431073659994118, 1, 2219461904620519430, 2336353695658680326, 2642527727880183814, 1976320915472171014, 1, 1, 1778259108611694598, 2246483536702521350, 2003219539623755782, 2336380023833387014, 2300737271771144198, 13, 2408542891932131334, 2768742428695076870, 2003456639249932294, 2129381807452487686, 2354482374775250950, 1805491413386166278, 2345738160915046406, 2030390404832313350, 2417567631841722374, 0, 1742029220791410694, 2147159252251394054, 1, 1327926925546176518, 1841081758148214790, 1, 2165305420479062022, 17, 1814218369950146566, 2066235437086482438, 0, 1, 1, 2183205461164285958, 1, 1, 2489423443807027206, 1, 2210341219276595206, 2489458499384664070, 2336292741394292742, 1, 1589766715752903078, 2552613008030303214, 0, 1544730677766086718, 1922602840621203462, 1017810333128827142, 1391424822123937798, 0, 2399807280933159254, 2507823895850532870, 1832820290584174598, 2471891263241789678, 2066629943221231622, 2525829463907287046, 1958859138073387462, 2111990811123113990, 2661068835895419054, 0, 1787407715410821126, 0, 2579635847555268614, 2246528097021140998, 2579662098454159366, 2381460507386159110, 2624540177219198982, 2714963107585064966, 0, 2354516773177430022, 2489269623630438406, 2624446301989569570, 2822864840457682950, 0, 2318142775840923654, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_6.v).add T3_4.v).add v.v) T1_6 T2_6 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix211 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix211 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([2776671487478066654, 3001482032722070838] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix213 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 0, 1714308075218804222, 989323982699085822, 1705105047234276878] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix218 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([3352976224793812998, 0, 4295517078412369926, 3971055964427616262, 3835345452935487494, 21, 0, 3917048029799753122, 3790802216368030922, 4610334710547186342, 4610501943337173062, 4412176008621114246, 4178050417829241510, 3317405715501820290, 7531605737860526, 7653814931156070, 1133517330516233154] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix235 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([3727259207404609542, 0, 0, 21, 7931716126345322, 21, 7795402579593834, 0, 152255979444238970, 8510716633495442, 1930654464334813162, 7750519283579834, 7856000684780050, 0, 21, 162125523444773342, 21, 7706424020154570, 8511898817823726, 21, 926927892425500570, 8336036625278746, 648250073656747202, 21, 7938609893448578, 21, 21, 8696170186802482, 7698319441005090, 0, 2012084296314180406, 774474112041185438, 88840547426318042, 2201028772213204322, 2209385059963787530, 1282984942198694862, 2354124771306685626, 1034376566315120970, 2461463493936789554, 7461056346368610, 214264036785593526, 1007566074346883986, 854826316752673466, 2254702531004180946, 314280011177312022, 2281442653238238210, 8035427272043702, 13, 0, 8458786790484106, 1161264606554466098, 746374888036412598, 21, 8897917777700570, 21, 7882539144571898, 117089260630141154, 8079819826933286, 0, 13, 2344484252557404690, 1651963451916510754, 13, 1534179367627590306, 2560560277790525754, 13, 13, 1840362569444445042, 13, 7689118950362270, 1389835480588156150, 0, 2245537002654054266, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

noncomputable def run_root_4_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_6.v).add T3_4.v).add T4_9.v).add v.v) T1_6 T2_6 T3_4 T4_9 v

theorem ok_root_4_9_0 : run_root_4_9 T5_0 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_4_9_1 : run_root_4_9 T5_1 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_4_9_2 : run_root_4_9 T5_2 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_4_9_3 : run_root_4_9 T5_3 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_4_9_4 : run_root_4_9 T5_4 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_4_9_5 : run_root_4_9 T5_5 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_4_9_6 : run_root_4_9 T5_6 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_4_9_7 : run_root_4_9 T5_7 suffix309 = some suffix317 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_7 ([0, 8495421113468410, 1211212856590103014, 0, 21, 8311447395992682, 8936612728005350, 8143320263961058] ++ tail) = some tail from by
      intro tail
      rfl) suffix317
  | decide +kernel

theorem ok_root_4_9_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.l T4_9.l T5_8.l suffix318 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.l T4_9.l T5_8.l ([0, 72055097670967502, 1850377420309663750, 1192871617985372166, 1854829293234811626, 7681748006713578, 1687205873002215082, 323102250722833978, 2380708584905241502, 261205697774715830, 2012462528075084462, 963768175401959542, 2417769795344715782, 7865872960986090, 1903492127891831274, 2678050853906020186] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_4_9_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.l T4_9.l T5_8.r suffix334 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.l T4_9.l T5_8.r ([0, 2858545521641214390, 2984620695812739078, 2867368002715710522, 3254998628115492998, 3064840290183772202, 3753891032500893242] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_4_9_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.l T4_9.r T5_8.l suffix341 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.l T4_9.r T5_8.l ([2093574318741311494] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_4_9_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.l T4_9.r T5_8.r suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.l T4_9.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_4_9_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.r T4_9.l T5_8.l suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.r T4_9.l T5_8.l ([1371999333888006794] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_4_9_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.r T4_9.l T5_8.r suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.r T4_9.l T5_8.r ([2893598576435264298] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_4_9_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.r T4_9.r T5_8.l suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_6.l T3_4.r T4_9.r T5_8.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_4_9_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.r T4_9.r T5_8.r suffix346 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_6.l T3_4.r T4_9.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_4_9_8_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.l ([8503909725504350] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_4_9_8_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.r suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.r ([882394514909478918] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_4_9_8_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.l suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.l ([242990750103707654] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_4_9_8_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.r suffix350 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.r ([1026532317792825902] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

theorem ok_root_4_9_8_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.l suffix351 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.l ([7585215084365962] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

theorem ok_root_4_9_8_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.r suffix352 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.r ([7896213885720082] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_4_9_8_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.l suffix353 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.l ([7744407426500330] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_4_9_8_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.r suffix354 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.r ([494453326797074846] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_4_9_8_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.l suffix355 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.l ([8213947851064562] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_4_9_8_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.r suffix356 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.r ([8855315997401286] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_4_9_8_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.l suffix357 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.l ([8531045353521782] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_4_9_8_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.r suffix358 = some suffix391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.r ([0, 1047, 1047, 1251, 1047, 1047, 1047, 1251, 1047, 1047, 1047, 1251, 1047, 1047, 1047, 1251, 1047, 1047, 1047, 1251, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1251, 1047, 1047, 251, 1251, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix391
  | decide +kernel

theorem ok_root_4_9_8_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.l suffix391 = some suffix392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix392
  | decide +kernel

theorem ok_root_4_9_8_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.r suffix392 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.r ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_4_9_8_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.l suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.l ([7621065226258314] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_4_9_8_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.r suffix404 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.r ([0, 1047, 1047, 1251, 1047, 1047, 1047, 1047, 1251, 1047, 1047, 1047, 1047, 1047, 1251, 1047, 1047, 1047, 1251, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1251, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_4_9_8_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.l suffix432 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.l ([8626720020161762] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_4_9_8_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.r suffix433 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.l.r ([864687262538768742] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_4_9_8_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.l suffix434 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.l ([0, 1251, 1251, 1251, 1251] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_4_9_8_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.r suffix439 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.l.r ([0, 1251, 1047, 1251, 1251, 1251, 1047, 1251, 1251, 1047, 1047, 1251, 1047, 1047, 1047, 1251, 1047, 1251, 1251, 1251, 1047, 1251, 1251, 1047, 1251, 1047, 1047, 1251, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_4_9_8_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.l suffix468 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.l ([7699263536736826] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_4_9_8_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.r suffix469 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.l.r ([8185484026706338] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_4_9_8_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.l suffix470 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.l ([7884835442084186] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_4_9_8_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.r suffix471 = some suffix495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.r T5_8.l.r ([0, 1251, 1047, 1251, 1251, 1047, 1047, 1251, 1047, 1251, 1047, 1251, 1047, 1251, 1251, 1251, 1251, 1047, 1251, 1047, 1251, 1047, 1251, 1251] ++ tail) = some tail from by
      intro tail
      rfl) suffix495
  | decide +kernel

theorem ok_root_4_9_8_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.l suffix495 = some suffix496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.l ([8301736999159298] ++ tail) = some tail from by
      intro tail
      rfl) suffix496
  | decide +kernel

theorem ok_root_4_9_8_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.r suffix496 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.l T5_8.l.r ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 251, 1047, 1047, 251, 251, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 1047, 1047, 251, 251, 1047, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_4_9_8_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.l suffix529 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.l ([8627630577779678] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_4_9_8_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.r suffix530 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.l T4_9.l.r T5_8.l.r ([0, 1047, 1047, 1251, 1047, 1047, 251, 1251, 1047, 251, 251, 251, 251, 251, 251, 251, 251, 1047, 251, 1251, 1047, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_4_9_8_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.l suffix563 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_4_9_8_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.r suffix564 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.l T5_8.l.r ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 251, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 251, 1047, 1047, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_4_9_8_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.l suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.l.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.l ([7717667538159890] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_4_9_8_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.r suffix590 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.l.r.v) T1_6.l.r T2_6.r.r T3_4.l.r T4_9.l.r T5_8.l.r ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1251, 1047, 251, 251, 251, 251, 1047, 251, 1251, 251, 1047, 251, 1251, 251, 1047, 1047, 1251, 1047, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_4_9_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_6.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_6.r T3_4.l T4_9.l T5_8.l suffix346 = some suffix623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_6.r T3_4.l T4_9.l T5_8.l suffix347 = some suffix623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix355)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_4_9_8_b8_b0
            · exact ok_root_4_9_8_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
            · exact ok_root_4_9_8_b8_b2
            · exact ok_root_4_9_8_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix352)
            · exact ok_root_4_9_8_b8_b4
            · exact ok_root_4_9_8_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix354)
            · exact ok_root_4_9_8_b8_b6
            · exact ok_root_4_9_8_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
            · exact ok_root_4_9_8_b8_b8
            · exact ok_root_4_9_8_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_4_9_8_b8_b10
            · exact ok_root_4_9_8_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix392)
            · exact ok_root_4_9_8_b8_b12
            · exact ok_root_4_9_8_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_4_9_8_b8_b14
            · exact ok_root_4_9_8_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix433)
            · exact ok_root_4_9_8_b8_b16
            · exact ok_root_4_9_8_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix439)
            · exact ok_root_4_9_8_b8_b18
            · exact ok_root_4_9_8_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_4_9_8_b8_b20
            · exact ok_root_4_9_8_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
            · exact ok_root_4_9_8_b8_b22
            · exact ok_root_4_9_8_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix496)
            · exact ok_root_4_9_8_b8_b24
            · exact ok_root_4_9_8_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_4_9_8_b8_b26
            · exact ok_root_4_9_8_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
            · exact ok_root_4_9_8_b8_b28
            · exact ok_root_4_9_8_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_4_9_8_b8_b30
            · exact ok_root_4_9_8_b8_b31

theorem ok_root_4_9_8_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l suffix624 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l ([2183458851644518406] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_4_9_8_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r suffix625 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r ([2867526332717470126] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_4_9_8_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l suffix626 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l ([2417339092005969926] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_4_9_8_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r suffix627 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r ([2966641241392050182] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_4_9_8_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l suffix628 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l ([2236556277209625778] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_4_9_8_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r suffix629 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_4_9_8_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.l suffix629 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.l ([0, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_4_9_8_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.r suffix632 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.l T3_4.l.r T4_9.l.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_4_9_8_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.l suffix632 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.l ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_4_9_8_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.r suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.l T5_8.r.r ([2300464532599001094] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_4_9_8_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.l suffix662 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.l ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 231, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_4_9_8_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.r suffix695 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.l T4_9.l.r T5_8.r.r ([2444342973168484358] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_4_9_8_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.l suffix696 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.l ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_4_9_8_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.r suffix710 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.l T5_8.r.r ([2497624232586720230] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_4_9_8_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.l suffix711 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.l ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_4_9_8_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.r suffix734 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_6.r.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_6.r.r T3_4.l.r T4_9.l.r T5_8.r.r ([0, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_4_9_8_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.l ([2336440226415702670] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_4_9_8_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r suffix739 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.l T5_8.r.r ([2894372008402899966] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_4_9_8_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l suffix740 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.l ([2237994892477330018] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_4_9_8_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r suffix741 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.l T4_9.l.r T5_8.r.r ([3146802286088614190] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_4_9_8_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l suffix742 = some suffix755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.l ([0, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix755
  | decide +kernel

theorem ok_root_4_9_8_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r suffix755 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_6.r.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_6.r.l T3_4.l.r T4_9.l.l T5_8.r.r ([3100851495377262410] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_06
