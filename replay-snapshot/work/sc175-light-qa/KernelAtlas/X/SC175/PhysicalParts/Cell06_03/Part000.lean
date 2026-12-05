import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_3.v).add v.v) T1_6 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1787197140506778146, 1696699027057285698, 0, 0, 0, 8232609750456186] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1481110841305602826, 0, 0, 1715868645962005798, 0, 5, 124688688415251590, 5, 7735758232231142, 8127338730527690, 7744399455468466, 8259133853924322, 7858653957544914, 5, 269520233968966610, 0, 5, 826819161630972858, 1380410012014222082, 5, 880844670534425538, 1524349243970558690, 5, 5, 746176846839683706, 196711424339401506, 1070013928047884434, 737248872442632818, 1596750366370830410, 0, 7339684485922286, 7085130439204502, 13, 7304517126028862, 6970866944769838, 5, 5, 7445151845121686, 304296077266263734, 7462812080483638, 13, 7664933534756134, 7472037971500350, 0, 13, 13, 13, 1105373921282104606, 1865866686624701266, 13, 916592473018038986, 5, 971523395873151546, 1660046562434226266, 0, 2073260736192190930, 2199634582516184234, 0, 7515477908372550, 7612097107364786, 8064894419688494, 0, 7340157644577926, 871723182476761842, 7348876436577470, 0, 1253956949372837294, 1731004249866771678, 871449910895975934, 1470085536549969118, 5, 1218244421053586798, 727308815334120902, 223283726044372502, 799172946789670470, 1487757497040116950, 259136686976409270, 1141367122115435710, 1200054491324357998, 1767103450006428742, 790578580118576582, 1506246236376669230, 7392186854144946, 0, 21, 9, 21, 556479330817940654, 21, 142587694650760806, 1105961941953682454, 1007112139367783346, 0, 5, 5, 1340631701655500638, 7498246507993842, 430863421136041882, 0, 7251843948879302, 7374645394238894, 7172730466803270, 21, 7365849435385198, 7445195146862102, 7506449635483134, 7313339483135670, 7576564993682798, 7515194373373382, 7497781788282078, 7375040162344150, 7515408401206342, 7664701673860318, 7603507021470910, 7735031889194030, 0, 142061298392366518, 7330974745017542, 430379558919739978, 294972579289243158, 1307675565331127138, 7181561204661638, 637158190643075914, 628563840782572742, 673371258754178438, 1596002320959675170, 7374861013884430, 1191249714348038818, 367346832098077538, 13, 7489492601940770, 970934735743804794, 7744880717986378, 205533905355856714, 1794548110304572794, 7858542506707618, 944726777879400670, 0, 21, 21, 0, 21, 7568298145774098, 21, 7778695348157598, 404200888001894818, 134999313260418962, 21, 8478882023973526, 8196389072316866, 909698540964347910, 0, 5, 5, 7761180538044006, 17, 7994551461985454, 8117172820728854, 5, 0, 5, 5, 791035594955299998, 1776866396651657666, 611270550328711698, 2425456129912869526, 8644982114458018, 2237495171674312710, 5, 1089867987277698962, 990789090558515038, 0, 8231050677329190, 1390527689646987410, 63047717983832210, 2139021385427427334, 0, 0, 2036985322616658490, 2271365583545047594, 0, 9, 9, 9, 2164360330933704434, 2064843253610295598, 1272854871428198406, 1, 2659775269237354502, 0, 3065158253224674038, 1, 0, 0, 7637623461145010, 7888380601640762, 0, 1210053851065320626, 2065878388310482950, 2975727528664817670, 0, 3109280674539257862, 3754402596157420174] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add v.v) T1_6 T2_3 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix209 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix209 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([2813513736059361730, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix211 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 7762060419071390, 5, 7977340656184430, 206540241987706046, 395594814747319846, 0, 5, 1042789461814942790, 1821173342950923074, 1362026134388088182, 2315720547687734366, 5, 5, 5, 2505394601431407450, 944344146292841202, 0, 7243012967964326, 150892575090777966, 13, 5, 7339693025271566, 313074766879661958, 7181534889598894, 483895039148310526, 7427696134417814, 13, 13, 7577075423817118, 7269959399620126, 7462889079500334, 340202088557456950, 0, 13, 13, 13, 1226619447746239942, 2090585019029437410, 1460393332055359022, 13, 13, 2340200545971450906, 13, 13, 13, 2199797308257941850, 0, 13, 5, 0, 5, 5, 5, 5, 7814355606003150, 52578420445421126, 7612277084438150, 2624534252192032502, 5, 5, 5, 5, 0, 5, 5, 5, 5, 1335180922374331170, 2766344865653823170, 3051650539646682346, 2954968284061669410, 5, 5, 0, 5, 835167039240412838, 5, 0, 5, 2063695361797241850, 5, 0, 2432902193704081986, 2604307638045701418, 2757658681163126282, 3378051562957027202] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_3 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix298 = some suffix312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_5 ([0, 7559355109825734, 7532975068503462, 385993562501684558, 484923246299323934, 7708793648925742, 7559032535280618, 7788000802712878, 7647010142268574, 0, 7743638760435086, 7822623594818750, 8038689935138430, 7805168369659334] ++ tail) = some tail from by
      intro tail
      rfl) suffix312
  | decide +kernel

theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_6.l suffix313 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_6.l ([7260855292927382] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_6.r suffix314 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_6.r ([0, 1361832285703249406, 1865848407411662126, 961328475212357222, 1577925731424410950, 1505674889325977182, 2036655434227522958, 1060170292661329630, 1712725985763270070, 5, 5, 1290117382970285510, 1803175871125658854, 1748956981143543222, 2171917139986881814, 1379960784397803038, 1910998490993925446, 897997172044209878, 1640536956926434654, 303944147872522094, 1244624629750832502, 1014739116044066702, 1838233743098125830, 429754829334740990, 1379310655022046798, 1298896283028692446, 1892905266848996542, 853400413787922014, 1596019311959350486, 1415682147431226974, 2063668364689022278, 925176721676705534, 1712752459882962302] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_6.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_6.l ([7374525814488118] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_6.r suffix348 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_6.r ([0, 21, 1159495341746167158, 21, 21, 376071664204521390, 1253772059872337422, 21, 457241577308298958, 808610265988865622, 1470278651315494166, 9, 862442518359318222, 1542072551407099278, 21, 961626834171076142, 7189885153132190, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 21, 1253745637233532486, 263, 263, 263, 263, 263, 1470014837252693438, 21, 9, 263, 263, 263, 263, 21, 7497143569292542, 6987806665064294, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 21, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 160356034265751334, 0, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 1015617244404653766, 9, 565802192980680494, 9, 263, 263, 263, 263, 1299361329810775574, 9, 9, 9, 263, 263, 263, 263, 21, 304831012561493366, 178106820315848702, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 7453239713373854, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_6.l suffix541 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_6.l ([6917970546663278] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_6.r suffix542 = some suffix558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_6.r ([0, 1163436604988071790, 1883480313254911550, 1901771608247246342, 1496790629265448582, 2045789953543118254, 13, 13, 708670202812129278, 1585944366051032870, 1586423297938038526, 2270359147419540958, 1023904310083198910, 1865439680967745086, 1253218600941182974, 2081041034669727526] ++ tail) = some tail from by
      intro tail
      rfl) suffix558
  | decide +kernel

theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_6.l suffix558 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_6.l ([7268980977937678] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_6.r suffix559 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_6.r ([0, 510924729293594622, 1361498060038872766, 21, 465897314783862734, 690699321389391870, 925246815660416846, 1640844077387750934, 21, 1006346488684486374, 996996778177863678, 1766558074933354174, 385096317862789118, 1042006197420433358, 96796147997859838, 780411318241935358, 21, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 357714775189102590, 1180866689697865654, 21, 222483752869060606, 420993482656817150, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 7224841623789390, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 672887335654219774, 1415053587356082174, 24993245512400894, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_6.l suffix696 = some suffix697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_6.l ([1097043325690584118] ++ tail) = some tail from by
      intro tail
      rfl) suffix697
  | decide +kernel

theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_6.r suffix697 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_6.r ([0, 5, 5, 5, 2091230239500803294, 5, 5, 1308281177680911734, 1902360487287331910, 5, 5, 1380075060609424878, 1992116009355451606, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_6.l suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_6.l ([7576819159014878] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_6.r suffix715 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_6.r ([0, 1272252234658225678, 1803333883064753438, 664732203166473966, 1371445337914351006, 817837127151656462, 1578549494201457758, 7874774390816534, 1043350450239184038, 853593502783643310, 1623251547964054822, 7549756704309222, 1024905601114709438, 1362473494616481198, 1956579149556489358, 782036496147291806, 1560807173464792310] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_6.l suffix732 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_6.l ([1272358264205483278] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_2_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_6.r suffix733 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_6.r ([0, 1767067934863138254, 2199044071882759470, 1892878586436656678, 2342829548153871758, 1910840388726300126, 2432761026517671190, 1487853772968304246, 2117847556170980710, 2108589934301421142, 1622583752976768782, 2288549158627319302, 5, 5, 5, 2325171155306028230, 5, 1964980087950417390, 2450907091611688254] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_6.l suffix752 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_6.l ([7339444680007454] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_2_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_6.r suffix753 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_6.r ([0, 1326066903457734254, 1875118987088502158, 682509373259390830, 1407184164314160686, 1406868002812468966, 1982888907666103814, 718292145752006654, 1451903793103904462, 1659341840140213694, 2082354741173558558, 1722453507136560542, 1722154912118218262, 2163147035887279486, 1200133033525518062, 1767208294570532374, 898330702276206422, 1694939997951499742, 205347826543296510, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 988059913248874494, 1802595685183266478, 412196998817914878, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1361796770534793134, 263, 997374481947287550, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1407228273452129838, 2010288385435901222, 790727430934372150, 1551422214358703558, 1487985452437741238, 2091001601144659390, 817441517378478046, 1587073182844591750] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_2_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_6.l suffix849 = some suffix882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_6.l ([0, 7339512360529406, 7058501273419478, 21, 7286778861063646, 7278033938738782, 6891572739055502, 7400930217053622, 7190158983278174, 7418574420139622, 7137580613386094, 7506281972755910, 7374594105925214, 7313141336555230, 105961848649940990, 7427224291716638, 7216453141716734, 7471444797287726, 7295995257212254, 21, 7462726047255742, 7445150693084558, 7173047083175430, 7506508742798614, 7383706882583878, 7594427184180550, 7445348835478902, 7638197263207654, 7603240532585686, 7515390902521270, 7243287401541198, 7567939936619846, 7453904175877502] ++ tail) = some tail from by
      intro tail
      rfl) suffix882
  | decide +kernel

theorem ok_root_2_3_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.l suffix883 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.l ([528904672971808334] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_2_3_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.r suffix884 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.r ([1559534096609729474] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_2_3_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.l suffix885 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.l ([318062323960247738] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_2_3_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.r suffix886 = some suffix918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.r ([0, 13, 13, 555758835948847102, 13, 13, 13, 263, 13, 1041778117099659206, 13, 681929676809052158, 1577539081137561046, 13, 13, 263, 263, 13, 13, 13, 13, 13, 13, 13, 13, 13, 552231913089544794, 1002138877258289510, 13, 13, 808532471147209658, 1204462210493555382] ++ tail) = some tail from by
      intro tail
      rfl) suffix918
  | decide +kernel

theorem ok_root_2_3_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.l suffix918 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.l ([816835981675814494] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_2_3_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.r suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_2_3_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.l suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.l ([87763015361650478] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_2_3_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.r suffix921 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.r ([0, 263, 13, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 13, 13, 263, 263, 13, 13, 263, 263, 13, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_2_3_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.l suffix947 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.l ([1583512246657770938] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_2_3_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.r suffix948 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.r ([1757665946366909446] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_2_3_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.l suffix949 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.l ([84737161332598114] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_2_3_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.r suffix950 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.r ([0, 1334617208201944798, 2045645058543197502, 1033297932259958534, 1847904090160373006, 1334388767296855918, 2036391843360415214, 263, 263, 1622926367207202302, 2279959383343373454, 1371129056333930014, 2118242775274101846, 1613699518845427334, 2252713755588697390, 1352868693402459822, 2063944853569412374, 1254723086227120762, 2198310761858604110, 516568154450506102, 1069934764750712930, 1466009638235284438, 2189268386402647190, 835809155990254390, 1312711329673556490, 1433784240851394046, 2540873780469701434, 755570835686986062, 1412405759132111058, 1415444781743480534, 2468456010122009702, 219, 1457046420711825650] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_2_3_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.l suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.l ([888814411362418478] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_2_3_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.r suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.r ([1991382681790880942] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_2_3_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.l suffix985 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.l ([0, 574036679036764158, 924904214113845246, 219, 263, 672966457374105598, 263, 263, 263, 219, 219, 219, 219, 219, 219, 219, 219, 219, 681789282096611326, 219, 219, 438893814519586814, 13, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_2_3_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.r suffix1018 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 1631485467876663046, 2252467722497564102, 219, 263, 263, 263, 219, 263, 13, 13, 263, 263, 13, 13, 263, 263, 219, 2432119718878969174, 219, 263, 219, 2423112519305780558, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_2_3_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.l suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.l ([601296517882817474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_3_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.r suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_3_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.l suffix1053 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.l ([7305006132259846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_3_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.r suffix1054 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.r ([1240974791886762518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_2_3_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.l suffix1055 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_3_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.r suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_2_3_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.l suffix1057 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.l ([187185254016724142] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_2_3_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.r suffix1058 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_2_3_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.l suffix1072 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.l ([0, 13, 13, 6979344707518406, 13, 13, 13, 13, 13, 285938682115375102, 13, 7111011644047358, 1602252322825019994, 13, 13, 186973701932810238, 1813477302228169658, 13, 13, 13, 13, 13, 13, 13, 13, 13, 7436475097804246, 1647521415132209510, 13, 13, 7128980919807662, 1849747991436505782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_2_3_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.r suffix1104 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.r ([2303833100029866518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_2_3_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.l suffix1105 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.l ([0, 7286769977560798, 913214773910397562, 7567862777941502, 7471367755918846, 7093513411006318, 1164963353887790038, 7374601924800134, 7163899326738134, 7453582614748934, 954279334599139702, 7743432836714014, 333266010658992462, 219, 219, 219, 219, 7515536600362302, 7366715547487310, 7787816173939854, 7884860679211834, 7304705010847214, 412250885916093590, 7576980310412590, 7515888284748902, 7761428171304206, 1062603219618680930, 8029271039503446, 657525054322741458, 7471504733851094, 1350270645418734090, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_2_3_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.r suffix1138 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.r ([0, 1336047363781984666, 13, 687977618545594490, 2676488377076277998, 13, 13, 971211813407920670, 1407590386537877802, 1467029985402912890, 3823591267183760442, 881992772164005894, 3591025244263755950, 1700742176533475870, 2105604348348117290, 219, 1569992643869413382, 13, 440490742104003642, 1, 13, 13, 1061530096119918890, 1, 1722930319669404398, 1, 954761396006015150, 1, 1755049254404194602, 1, 1161049084284747782, 1700816728597434374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_2_3_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.l suffix1170 = some suffix1196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.l ([0, 13, 13, 13, 13, 13, 13, 13, 348865948432556030, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 114916553687215910, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1196
  | decide +kernel

theorem ok_root_2_3_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.r suffix1196 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_2_3_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.l suffix1210 = some suffix1243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.l ([0, 6900256831901686, 13, 219, 219, 13, 13, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 7093873396199054, 13, 7383723727080902, 70214808420601174, 13, 13, 7208059313040982, 421161327820647758, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1243
  | decide +kernel

theorem ok_root_2_3_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.r suffix1243 = some suffix1276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.r ([0, 13, 13, 1218478783961125778, 1600888928357511822, 13, 13, 1163454822659591494, 13, 219, 2253880088016843406, 219, 219, 219, 13, 219, 219, 13, 13, 1295290665904587406, 13, 13, 13, 13, 13, 1943791420088660622, 13, 219, 1849066294789906646, 219, 13, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1276
  | decide +kernel

theorem ok_root_2_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_6.r suffix882 = some suffix1276 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.l T4_3.l T5_6.r suffix883 = some suffix1276
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_2_3_6_b17_b0
            · exact ok_root_2_3_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
            · exact ok_root_2_3_6_b17_b2
            · exact ok_root_2_3_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
            · exact ok_root_2_3_6_b17_b4
            · exact ok_root_2_3_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
            · exact ok_root_2_3_6_b17_b6
            · exact ok_root_2_3_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
            · exact ok_root_2_3_6_b17_b8
            · exact ok_root_2_3_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_2_3_6_b17_b10
            · exact ok_root_2_3_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_2_3_6_b17_b12
            · exact ok_root_2_3_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_2_3_6_b17_b14
            · exact ok_root_2_3_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
            · exact ok_root_2_3_6_b17_b16
            · exact ok_root_2_3_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1054)
            · exact ok_root_2_3_6_b17_b18
            · exact ok_root_2_3_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
            · exact ok_root_2_3_6_b17_b20
            · exact ok_root_2_3_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_2_3_6_b17_b22
            · exact ok_root_2_3_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_2_3_6_b17_b24
            · exact ok_root_2_3_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_2_3_6_b17_b26
            · exact ok_root_2_3_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_2_3_6_b17_b28
            · exact ok_root_2_3_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
            · exact ok_root_2_3_6_b17_b30
            · exact ok_root_2_3_6_b17_b31

theorem ok_root_2_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_6.l suffix1276 = some suffix1293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_6.l ([0, 21, 21, 21, 21, 7567717327580534, 21, 21, 7444743572368878, 21, 21, 21, 21, 7734825538186310, 7620519010307294, 7620665005550806, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1293
  | decide +kernel

theorem ok_root_2_3_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.l suffix1294 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.l ([7383407270194430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_2_3_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.r suffix1295 = some suffix1323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.r ([0, 21, 110219443499106758, 263, 263, 263, 263, 241165822196850686, 470713666721129054, 21, 250344611365139166, 263, 263, 263, 263, 21, 24826969322614550, 551506235281793630, 21, 6869515889983966, 7661095675875858, 456926218999045238, 21, 8371787898333554, 29779171900936942, 547191752014750142, 21, 7115673710977406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1323
  | decide +kernel

theorem ok_root_2_3_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.l suffix1323 = some suffix1324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1324
  | decide +kernel

theorem ok_root_2_3_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.r suffix1324 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.r ([7563153238164490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_2_3_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.l suffix1325 = some suffix1326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.l ([7207716968992190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1326
  | decide +kernel

theorem ok_root_2_3_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.r suffix1326 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
