import MUB6Joint.FirstArithmetic.Parts.Slab10_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_8.v).add v.v) T1_10 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2154673361507937358, 1893209496590642478, 1830396596218641414, 1704093496479284478] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix4 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1513979140493393510, 167420831020269566, 1504558524849938326, 0, 1630307986192448790, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix10 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([5, 1963575058340510878, 0, 2922842350855885538] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix14 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix15 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix16 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3242598074860999286, 0, 13, 0, 4607802550860236658, 21, 17, 17, 4607749843117852610, 21, 4075763318087403242, 0, 0, 13, 0, 21, 21, 21, 21, 21, 21, 0, 4033117098611743578] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix39 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 2947934283540258822, 1677356990602854406, 5897367617442198, 0, 13, 13, 13, 0, 17, 3832569093033960858, 4580851321773066146, 4598180424138163778, 4490094067440920274, 17, 17, 17, 3233590462852920994, 17, 4300942711385286274, 4111792021108089922, 4607952135930652626, 4607477868675876362, 13, 4382007470645629986, 4590166384157485050, 4607785551450646114, 3616396268138468650, 4580429109341702250, 4210871027832162026, 3616395774435554626, 13, 0, 17, 17, 17, 17, 17, 17, 17, 13, 3751504239645418882, 13, 4012712974919403098, 13, 3679446392380634578, 13, 3994698331768727242, 13, 3643417711107757578, 13, 3886612065018611434, 13, 13, 3832568573301024618, 0, 3161533367073072426, 17, 2819259898555999682, 3323662953498502962, 4607671868271616862, 4608041110854386714, 3499303133353587262, 4048742055561315570, 4445147497201221638, 3170540197590160046, 2910211878882590726, 0, 17, 17, 3526324859630806218, 17, 17, 3341676871198598738, 17, 17, 3787533320249582650, 4021720535030916442, 3994698782865835450, 3625403621919732970, 3715475984035529486, 3850583646015333890, 3931648843164705962, 3458770229783508298, 3472281518610391886, 3760511473276356226, 3823562409459860762, 4319187514227900622, 2716941447491973126, 2424304013367992326, 1270023753017320498, 0, 13, 3501865376317368602, 3808268480099084898, 0, 13, 13, 3934325289149696906, 0, 4086603252532176962, 4608242930885166946, 4105154212421871986, 3969676787962628306, 4608326493843974242, 4194056324791232738, 4607372134722267258, 4607380793518721338, 4167782394975250538, 4608467213993404226, 4357346995293759866, 21, 0, 13, 13, 13, 4608607736473102706, 13, 13, 4607803117569009618, 13, 21, 13, 4607794115493537946, 13, 4608897870078429714, 13, 13, 13, 13, 13, 13, 0, 4607257957546412010, 21, 21, 4607583820951062218, 21, 4607645252014835586, 4608705103506864386, 4607495426170783618, 21, 21, 21, 4607583120972245058, 4607443057906648890, 4608590178655095210, 5, 4366494932036520506, 4609347003288844634, 4140347380747061506, 4607794304136808506, 21, 3852644770050771170, 0, 13, 17, 21, 17, 17, 21, 17, 4607389503628945458, 4544137486001440562, 21, 21, 13, 4607213951433066482, 13, 4608172759407135090, 13, 4327964617837570010, 13, 21, 13, 4363993028493953194, 4607890983640590906, 3672958181583219034, 4608985907974351346, 0, 21, 4066756874762397962, 21, 4608793240816100962, 21, 21, 0, 21, 17, 21, 17, 21, 21, 4598181055522719458, 5, 21, 21, 21, 21, 4246900181295097802, 4373001692620785322, 4607759931428661634, 5, 4608227198724527546, 4608688253905033730, 3780801130452227266, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix249 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 6863953223739498, 0, 0, 13, 0, 0, 3508309512386258866, 3377908322791925362, 0, 6258109707659714, 0, 2005448417375985662, 4609328810160154754, 0, 13, 0, 0, 4273921285703674330, 4229220825502325018, 3245022556503152850, 3415904885810404178] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_8.v).add T3_9.v).add v.v) T1_10 T2_8 T3_9 v L5

noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_9.v).add T4_0.v).add v.v) T1_10 T2_8 T3_9 T4_0 v

theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix273 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix273 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix273 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix273 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_9_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.l T4_0.l T5_4.l suffix275 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.l T4_0.l T5_4.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_9_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.l T3_9.l T4_0.l T5_4.r suffix277 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.l T3_9.l T4_0.l T5_4.r ([0, 5, 3263089835212019226, 3672680752463483922, 3407354765955307866] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

theorem ok_root_9_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.l T4_0.r T5_4.l suffix282 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.l T4_0.r T5_4.l ([0, 3038797820749420242] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_9_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_8.l T3_9.l T4_0.r T5_4.r suffix284 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_8.l T3_9.l T4_0.r T5_4.r ([0, 3417712483064878162, 3246233060820484958, 2463001196930164322, 9, 3381770954391698098, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_9_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.r T4_0.l T5_4.l suffix291 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.r T4_0.l T5_4.l ([0, 0, 5, 5, 5, 2794380639015540842, 5, 5, 2604833553489336730, 2299318304734452290, 0, 5, 2928925575273781386, 2749273904764688818, 2722129385145506034, 2874846886227876266, 2892606387236378882, 2641011360179165834, 2577750099899718106, 5, 5, 2920472091109104330, 3063971536051378802, 2884381317884025850, 2875242297543367634, 5, 5, 2164263908095826210, 2343818435194001714, 2074129982254226042, 1875963086108629474, 5, 5, 5, 2254344181126273906, 2668622217989856242, 1435120607309077146] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_9_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.l T3_9.r T4_0.l T5_4.r suffix328 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.l T3_9.r T4_0.l T5_4.r ([0, 3073137992366299058, 3333727165987428026, 0, 5, 3010105387631253002, 2830532984912746226, 2830471897668392210, 2974014665857701730, 3018795893487834642, 2435, 2463, 5, 5, 2983778413933762650, 5, 3127128136525813874, 2956598048676911522, 2463, 5, 2218633413424846322, 5, 2461053385571309242, 2218430635326838698, 2020343140182922778, 5, 5, 5, 2344654475219704050, 0, 13, 2830340841145438638, 3045479258534319170, 2463, 2397405938544197734, 3154238055829739354, 13, 3037795697765127962, 3145786302142616754, 3198922139965069194, 3324570399118726706, 2463, 2463, 13, 2335911660922869634, 2596187663530727394, 2182639740195444706, 13, 2721373385220167970, 2936478151020124274, 0, 2964708322432784282, 2955415542388921930, 2435, 2435, 2856344708593186810, 2784067444158314178, 2435, 2435, 3100044639827138930, 3162831375317342410, 2435, 2463, 3117742216072665602, 3189391023981730138, 2435, 2463, 2424936305600239610, 2325707928301999826, 1975130693948151834, 1650898549149275722, 2244572401293596762, 2091195352794273546, 1551669184000170194, 925599356478822050, 5, 2578067377052719346, 2326490131046865458, 1844707280562428446, 2523953503676668410, 2460736232368380266, 2092214852222196522, 2703, 0, 2874104720485070042, 2774726753578435406, 2463, 2467, 2693740614021797226, 2585364205298738182, 2467, 1684416569216147462, 3261493079370110930, 3323972162142008930, 2463, 2463, 3161991477777979458, 3089538360202254066, 2463, 2467, 13, 1317562374798496734, 1919847778558088554, 718258169210479658, 727107038334640806, 2514867766624786466, 13, 2463, 2707, 2352368753099937930, 2171737233785100058, 2467, 2467, 3226154894641600970, 0, 5, 5, 5, 3109852213648825146, 5, 5, 0, 5, 3128086969305799266, 3227184208073988634, 3262271171889994194, 3361086738599516546, 4199394718154496578, 4203279017438538058, 5, 3370436581260270482, 3245144739346914638, 3344215357899415046, 5, 5, 2713351493292923234, 2470931057185135266, 2335973069702568530, 5, 2588235606970604726, 2910919997951843074, 3018404286041168802, 0, 5, 3253184481586059922, 3091705453139205158, 3145643267224247350, 1, 3315882826758363978, 3109499597320363382, 3172321431056817614, 5, 5, 3253966791587667422, 1, 1, 1, 5, 5, 2470737113985850266, 5, 2695116540050676474, 2434584759607762086, 2308492989330103494, 5, 5, 5, 2605853314549554718, 0, 3333976776442387026, 3464146034010102282, 2463, 2463, 3432558791797775138, 3616476601723656938, 2463, 2467, 3379329096608652282, 3473640960552868918, 3334952540000231046, 3465416388779188150, 1, 3626239731576085814, 3361630677979258878, 3307359015591780350, 2722226416388151842, 2677041169992522186, 2463, 2707, 2658912044555705026, 2595580501288819322, 2703, 2703, 5, 2830383038322449298, 2606003277275340102, 2516028316209651158, 2839275570800368678, 2821094226853370966, 2506800699711430326, 2362729775107153862, 2110634630792091770, 1957556996567734194, 1839697215291922938, 1695239499287632338, 1025355184840121010, 385809832122464922, 2290875492061944618, 2136829245547092906, 1777429388250324086, 1632924057785604946] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_9_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.r T4_0.r T5_4.l suffix539 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.l T3_9.r T4_0.r T5_4.l ([0, 2543216380019218746, 0, 5, 2606030087383947338, 17, 1995093210111940898, 2578814486198622690, 2435, 1976770089948552238, 2443, 5, 2391409229404773614, 5, 2741198961267186570, 2409141406221213446, 2148214419904601670, 5, 17, 5, 1876878188043311394, 1107884212352686586, 5, 17, 17, 0, 17, 1292407800276068938, 17, 1705893565248314390, 0, 2407659833428810498, 2435, 1427638222854708878, 2435, 2074401793453858046, 2435, 909609362238263294, 2435, 2705020124162694366, 2633112200893439254, 2129838639189401598, 1814947540505825230, 2560948371158212350, 2389961135802556414, 1859349707803095038, 1517357782211031038, 1822667394535922378, 1453676093843184170, 900718028491586726, 684545563774126842, 1318444358675995726, 611828307364682774, 432343306292301246, 207163685286497294, 5, 1949036292511636550, 17, 1256502123350162846, 1867869829021572566, 1498904736076668502, 1089868275989233646, 873695819882532510, 1062845798483242238, 0, 1089868275252514054, 2443, 17, 783535221733395926, 846278208527670218, 17, 1071168030495791858, 17, 1580276875188980902, 13, 1391046311254183198, 1408858614372817882, 17, 17, 378212268882357114, 981483134760021174, 2867954887210048558, 2273989530297871470, 2156666749083516926, 1697484320788581878, 1697195971726809458, 63048919462026438, 279221141650910194, 1247213544559091358] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_9_0_4_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l suffix629 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l ([0, 2507215323598427786, 2291496579171029750, 1733884804804626154, 1499680375065207994, 2435, 2455, 2443, 2455, 2759495392662919706, 2714904173907810602, 2166211990338411330, 2021683583459846482, 2463, 2463, 2471, 2463, 1859176630329546538, 1472351620124865746, 1265510667147888498, 1107884894561519058, 1480988645249783746, 999482455394571602, 918733298179967042, 738589579004741258, 5, 1931691603018127634, 17, 1499697507689007418, 1976287129499605706, 1589576343757003290, 1391610678830336858, 1256432544318761450] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_9_0_4_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r suffix662 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r ([0, 2030006325313282414, 1849655631664349270, 1472218955470742438, 1, 2455, 1498102181963710510, 2455, 1174567800484344694, 2535288850889570042, 9, 9, 9, 2463, 2463, 2455, 3434451666037015418, 1364045326399513438, 954762721627669570, 954156187708294046, 585441035005240538, 666197947862750174, 1634806420421982074, 9, 9, 1238489593050536002, 1008718342721791562, 1265140762310633610, 1264920928704964490] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_9_0_4_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l suffix691 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l ([0, 1499371554032093162, 1490126989115172554, 1292100177538910394, 1300905247043098498, 17, 1354772297372964898, 17, 9, 1706246212986333890, 1670050487768721842, 17, 1624891260293618074, 1134633207449937634, 17, 936413079396026250, 17, 17, 1355053926967724426] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_9_0_4_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r suffix710 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r ([0, 1, 1309745449379706514, 1, 1, 1, 9, 9, 1651904293893023962, 9, 9, 9, 972274827957261978, 1, 1, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_9_0_4_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l suffix728 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l ([0, 2435, 2435, 2435, 2459, 2435, 2435, 2435, 2435, 2435, 2463, 2475, 2463, 2435, 2435, 2435, 2435, 729195491018938562, 251946489885906434, 486387497612249402, 279222219335886698, 2435, 2435, 8979256648878666, 8777204048615522, 1598169341239499838, 2463, 1062847639635684414, 990623160172948130, 2435, 2435, 2435, 2435] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_9_0_4_b7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r suffix761 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r ([0, 2463, 2467, 2455, 908670476983727178, 2459, 2467, 2459, 854314668326385042, 2463, 2463, 2455, 2455, 2463, 2467, 2459, 2467, 332606662573548542, 377352387551855238, 207032898441909682, 305830675397334138, 2467, 7788645338846078, 8592696439994050, 8425742387819858, 2463, 2707, 1008365025828096298, 1026168429774563338, 2467, 2467, 2703, 746883525607930010] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_9_0_4_b7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l suffix794 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l ([0, 2443, 1107171092070791234, 1210718389890480514, 1219628986740947122, 873080230384122434, 890936539737602298, 1080069882792827402, 1079990889754450234, 1544046060088576842, 1516875152081513018, 1516866167009983154, 1507779966126922234, 1372856300122131410, 1354701404642654906, 1390747664998636306, 1381661464115559010, 675318332390197602, 729176947404429362, 17, 972107186793896090, 459057374598126090, 512942412251117786, 801031715906943458, 827965490180036890, 1184022385006226186, 1192871409205651970, 17, 1008329042592287618, 1017195676157586042, 17, 1161143669746711090] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_9_0_4_b7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r suffix826 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r ([0, 1116037725636106042, 1115914709183018594, 1219549959342839802, 1228478096839718746, 899811995165718506, 908705008420116226, 1079911862356318338, 1079850409964369882, 1498746576161626450, 1489633961229752466, 1498693730884114786, 9, 1336572854492559826, 1327469061423487242, 1372584042145618370, 1372522589753645362, 765056322511419194, 791954869462832738, 990042514955605986, 1, 548839413903857626, 566739583463339762, 836902432359880802, 845848162042812346, 1201755583417379114, 1201650133380511850, 1291686692447721778, 9, 1026088680822045082, 1025983247965026522, 1161073412671797650, 1161011943099955458] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_9_0_4_b7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l suffix859 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l ([0, 5, 2931102579314138334, 9, 2912678561934482894, 2913070236347408030, 2300923313160244758, 2156526959345888326, 3012060994638921726, 9, 5, 5, 2093802793851690254, 1769894974021672350, 1715544104216611834, 5, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_9_0_4_b7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r suffix876 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r ([0, 9, 9, 9, 9, 4605589127671658690, 4186051241820903326, 2066252862817815298, 9, 2849922877796097862, 9, 9, 9, 9, 9, 9, 1823939088672472222, 1724437735945800362, 1670288334466812602, 9, 2228980901554282142, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_9_0_4_b7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l ([2156298329647287034] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_9_0_4_b7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_9_0_4_b7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l suffix902 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l ([0, 2876675654886105078, 2463, 2120682244625034966, 2463, 2606151491992092670, 2463, 1904403570092994446, 2475, 2966659497357303806, 2867642049539760126, 2390801216135753654, 2255473677176811038, 1, 2696241110519476222, 2255552236515831806, 2129302252578565822, 2102483945516965446, 1769772086928088862, 1562641155354873406, 1526331123877891206, 1778312372382040062, 2703, 1319358531079229134, 1301080541837290774, 5, 2255826036795301886, 1940776071868927790, 1868481232427945398, 2246440125112672254, 2066401881680969726, 1769577447090057142, 1706298645946453558] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_9_0_4_b7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r suffix935 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r ([0, 2463, 2463, 2463, 2463, 2463, 2463, 2463, 2463, 2750605839429562366, 2552258657519259230, 2165226020467305710, 9, 2579147695832141822, 2416947997781733246, 2048070634166455678, 1975876932615146630, 2463, 2463, 1490091401015413570, 1471901209494817338, 2463, 2463, 2463, 2463, 2057764667409407894, 1940354623908097454, 1814253507924937870, 9, 1850352476278001662, 2463, 1661086951150906630, 1624917597032451102] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_9_0_4_b7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l suffix968 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l ([0, 1841204221549464686, 1796036507218930562, 17, 1714901388132010730, 1706052071874841814, 1669900361481972714, 1633897892612631514, 1615813288567806778, 1994168322155326566, 13, 1895062578865523902, 1786923557279624162, 17, 1517033550474906434, 17, 1382021992259538046, 1372883031998278562, 1408779896212097794, 1751158960878324766, 1661174602843639102, 1634038844848852078, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_9_0_4_b7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r suffix991 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r ([0, 1768909528137304762, 9, 9, 9, 1642782204263144226, 1615668402141141626, 1597728667343116978, 9, 9, 9, 9, 9, 1858937213801999374, 9, 9, 9, 1507912139450018434, 9, 9, 9, 1363779230339279578, 1354675394320517682, 1399711235975436922, 9, 9, 9, 17, 9, 1615927835345152962, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_9_0_4_b7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l suffix1024 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l ([1256503734457047266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_9_0_4_b7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r suffix1025 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r ([1116804656468862914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_9_0_4_b7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l suffix1026 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l ([1193250156601075994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_9_0_4_b7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r ([1417911194251536474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_9_0_4_b7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l suffix1028 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l ([8803846571862938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_9_0_4_b7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r suffix1029 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r ([0, 35773707454055746, 27021009687848506, 13, 8311789777380946, 13, 8636806139373338, 8522568515728882, 450359521207892226, 216172623700854634, 522407699831589146, 585229447736215538, 8874584427702722, 8646014699448338, 207093968581274034, 269933360211503226, 8857044095584626, 13, 27020588780595570, 8918340901374050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_9_0_4_b7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l ([414074361040546554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_9_0_4_b7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r ([791910665658771938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_9_0_4_b7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l ([1886901531408604398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_9_0_4_b7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r ([1832269023125072810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_9_0_4_b7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l suffix1053 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_9_0_4_b7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r suffix1054 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_9_0_4_b7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l suffix1055 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l ([774617598532386726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_9_0_4_b7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r suffix1056 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r ([0, 1044834044569279550, 846675909721352978, 1098630463701830418, 1107453030902794770, 603481096345050422, 360287012451306482, 855391931560315794, 873221732375726722, 1508704303391760038, 1409458140265454942, 1481286554849324134, 9, 1193452088899248046, 1125669593521778198, 1292100022919163086, 1282943418932333538, 801639871218686826, 657524854673578602, 756603517759253226, 720495650266917378, 414330174390975494, 243193594449767162, 468373004135336802, 441245964832074354, 1080862815667494046, 9, 909725716537908742, 756603517917879614, 909628675494407366, 936474437297843154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_9_0_4_b7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l suffix1087 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l ([1237836899295775822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_9_0_4_b7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r suffix1088 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r ([1363621209902205810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_9_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_8.l T3_9.r T4_0.r T5_4.r suffix628 = some suffix1089 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.l T2_8.l T3_9.r T4_0.r T5_4.r suffix629 = some suffix1089
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1024)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix859)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix728)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix691)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix662)
            · exact ok_root_9_0_4_b7_b0
            · exact ok_root_9_0_4_b7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix710)
            · exact ok_root_9_0_4_b7_b2
            · exact ok_root_9_0_4_b7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix794)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix761)
            · exact ok_root_9_0_4_b7_b4
            · exact ok_root_9_0_4_b7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix826)
            · exact ok_root_9_0_4_b7_b6
            · exact ok_root_9_0_4_b7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix902)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix900)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix876)
            · exact ok_root_9_0_4_b7_b8
            · exact ok_root_9_0_4_b7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix901)
            · exact ok_root_9_0_4_b7_b10
            · exact ok_root_9_0_4_b7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix968)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix935)
            · exact ok_root_9_0_4_b7_b12
            · exact ok_root_9_0_4_b7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix991)
            · exact ok_root_9_0_4_b7_b14
            · exact ok_root_9_0_4_b7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1028)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1026)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1025)
            · exact ok_root_9_0_4_b7_b16
            · exact ok_root_9_0_4_b7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
            · exact ok_root_9_0_4_b7_b18
            · exact ok_root_9_0_4_b7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1029)
            · exact ok_root_9_0_4_b7_b20
            · exact ok_root_9_0_4_b7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1050)
            · exact ok_root_9_0_4_b7_b22
            · exact ok_root_9_0_4_b7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1055)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
            · exact ok_root_9_0_4_b7_b24
            · exact ok_root_9_0_4_b7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1054)
            · exact ok_root_9_0_4_b7_b26
            · exact ok_root_9_0_4_b7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1087)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1056)
            · exact ok_root_9_0_4_b7_b28
            · exact ok_root_9_0_4_b7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1088)
            · exact ok_root_9_0_4_b7_b30
            · exact ok_root_9_0_4_b7_b31

theorem ok_root_9_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.l T4_0.l T5_4.l suffix1089 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_9_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.l T4_0.l T5_4.r suffix1089 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.l T4_0.l T5_4.r ([3209248931242318554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_9_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.l T4_0.r T5_4.l suffix1090 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_9_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.l T4_0.r T5_4.r suffix1090 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.l T4_0.r T5_4.r ([2804452325322050322] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_9_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.r T4_0.l T5_4.l suffix1091 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_9_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.r T4_0.l T5_4.r suffix1091 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.r T4_0.l T5_4.r ([0, 3128183751029300718, 3063963254150667542, 2911878178119097982, 2749555506128715774, 1957679002688692014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_9_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.r T4_0.r T5_4.l suffix1097 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_10.l T2_8.r T3_9.r T4_0.r T5_4.l ([3066683964652526870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_9_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.r T4_0.r T5_4.r suffix1098 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_10.l T2_8.r T3_9.r T4_0.r T5_4.r ([0, 2525255167337065694, 9, 2399465754485542910, 2164887697303121486, 2057104333369429222, 1984814003643796526, 2147327070677585166, 1697441590366773246, 1633916472639508078, 1696773061319404606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_9_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_8.l T3_9.l T4_0.l T5_4.l suffix1109 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_8.l T3_9.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_9_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_8.l T3_9.l T4_0.l T5_4.r suffix1109 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_8.l T3_9.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_9_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_8.l T3_9.l T4_0.r T5_4.l suffix1109 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_10.r T2_8.l T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_9_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_8.l T3_9.l T4_0.r T5_4.r suffix1109 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_10.r T2_8.l T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_9_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_8.l T3_9.r T4_0.l T5_4.l suffix1109 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_10.r T2_8.l T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_9_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_8.l T3_9.r T4_0.l T5_4.r suffix1109 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_10.r T2_8.l T3_9.r T4_0.l T5_4.r ([890291510325550622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_08
