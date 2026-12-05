import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix888 : List ℕ := []
private def suffix682 : List ℕ := [21, 21, 0, 3674405136634108026, 13, 3110412848659969394, 0, 52426408110062066, 890393412908350042, 755678811176680130, 1715603181796325858, 0, 3038409192620534578, 0, 0, 7276440910486322, 7302503812094186, 7398070660193414, 21, 0, 7231508542786846, 898468905492942846, 21, 26579765895155622, 665677678125072382, 0, 8045318912804986, 8670133549614778, 0, 8546209068677954, 1480765794361441782, 8089504215059662, 1142736883536048126, 837075800841222490, 2057076309514173434, 8422532355664950, 1516626762185650118, 1025936713633779294, 504400049547090466, 2084169705440685062, 8899070502194550, 1714980363989602126, 1265507455257057154, 2534941972153727818, 0, 468370218527480162, 8485278056532026, 8810152759446474, 945566812319668058, 8739888407381618, 216168597249829242, 8695563124575114, 53994824032758338, 297234425008097954, 675536325967235058, 0, 1535309663127985422, 9, 1161247612803264510, 2452738948102344550, 1913286577089911370, 2786356266601430174, 1454051356484529550, 2651019897188757222, 477130877192589206, 1840794082380468222, 13, 1071262980893580430, 2003015521363181302, 1805728302786452494, 9, 1355351246086868990, 2605940809507548758, 2111867172739897722, 2903494249694772122, 1652816738681400614, 2813237865610816926, 675535808772157222, 9, 1125693204212943966, 2201393944362770142, 1310208847224713046, 7857070339844898, 0, 21, 1160294538851897342, 0, 21, 21, 7820507300932814, 7355083408133614, 21, 7913574518853038, 21, 8054269976324362, 8097738816121958, 21, 7566413003718110, 21, 8229430952725506, 21, 0, 1, 881026003502493694, 1079229256168148990, 1, 1, 1025370061552078846, 2263147878260412414, 1132876903050620926, 1, 440258472028868606, 314447163518644222, 1, 1, 7337938207915926, 1434433557950586878, 701475746129883134, 8442249877135294, 1615492635761278974, 1642162725528575998, 0, 21, 8212890697051526, 21, 7707880220516142, 8291962140043298, 8467393749232586, 7905544124570026, 7857001942416806, 8274025228602542, 8484637867297698, 8054346815368406, 17, 8617854463884614, 431134497988156934, 8591295699486458, 8986689646136026, 8160940201990362, 314300083715710102, 17, 8810265065581338, 8318461542243478, 0, 1237048997438803966, 2308281279820115966, 1326620283193032702, 1, 1021552737467695102, 2461455988425781246, 1281680683425406974, 2325970446796017662, 575551367555264510, 1759299015538757630, 737149559722168318, 413816763585949694, 1840512797010939902, 629256193354043390, 1, 1417439564906221566, 2479550221551988734, 1488917278845468670, 2362131648831528958, 231, 2695828127193239550, 1471078518971744254, 2506255401105772542, 710879486083239934, 1921560723672961022, 881405708464971774, 1, 513291959677161470, 2020832892650934270, 755581540830724094, 1939293871139074046, 1043394885245214102, 1894249595135909886, 971824776690970622, 8581575001632358, 1201639539267260414, 1255239241320497150, 386865371508412118, 395767782510481406, 0, 2145939121992736766, 2470859982059343078, 2336042444695596918, 0, 2470586658930978470, 2812859393092833102, 9, 9, 9, 2975227036830002614, 2480450330499157910, 0, 2569287361714098174, 2569780732559208446, 2884961831109447678, 9, 2686469660673245182, 2263957101520515070, 2075364289187696638, 0, 2047380727682571614, 0] ++ suffix888
private def suffix675 : List ℕ := [3701453123188844386, 0, 0, 0, 0, 3228302484616792858, 2652616381396655010] ++ suffix682
private def suffix642 : List ℕ := [0, 0, 13, 17, 0, 0, 13, 13, 3444616003992398546, 0, 2544529826913585858, 2157221294021155442, 2715666595615722034, 17, 1769911214598064978, 1481681736026884930, 1508703419724057218, 3057939960818633498, 17, 17, 17, 13, 3265105612539378450, 13, 17, 17, 0, 17, 17, 17, 0, 0, 2130200151858526586] ++ suffix675
private def suffix558 : List ℕ := [0, 2993921789973055810, 13, 0, 2634601990967313986, 2301337195020976742, 0, 17, 17, 17, 17, 1823955186388183338, 1625797808023971530, 1526716851594341098, 0, 0, 0, 3003491938786585106, 13, 3183257692325841386, 13, 0, 0, 17, 17, 17, 17, 13, 17, 2598573570986379914, 17, 3634403049110769822, 2535523421418776858, 2103178948045441074, 2535522850737359354, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2670630762307733954, 17, 1968070700730059250, 1832963399170418994, 1769860408125442394, 1841969267664972482, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1941048519596632658, 1589768641980951058, 2805738819496094210, 17, 17, 17, 17, 17, 0, 17, 1887007118894106666, 1769913567061051650, 17, 17, 2229237463191130942, 0, 0, 0] ++ suffix642
private def suffix552 : List ℕ := [204987030587832378, 0, 8011471660923338, 0, 0, 2363826162932491490] ++ suffix558
private def suffix533 : List ℕ := [2867070045471635138, 5826237317765450, 0, 5, 5, 0, 5, 5, 2542258015478740298, 2614306847665943906, 5, 5, 5, 5, 0, 0, 0, 5, 0] ++ suffix552
private def suffix521 : List ℕ := [0, 4384141135986999302, 0, 5, 0, 5, 5, 0, 4456708083509108742, 0, 0, 4086009685965011526] ++ suffix533
private def suffix508 : List ℕ := [0, 21, 4608260462389310634, 3996276172952966506, 13, 0, 0, 4527815278291854802, 4177317359820829238, 13, 3425024831693779662, 4608358696980084170, 2947940214690403562] ++ suffix521
private def suffix496 : List ℕ := [3788428893161101618, 3878720788344195042, 2759964925223441506, 0, 0, 3083639812204630022, 2804619091995574278, 0, 0, 3218167594631299078, 1, 0] ++ suffix508
private def suffix419 : List ℕ := [2713638685414819682, 0, 0, 0, 13, 2623452342085667934, 2515647425980619450, 2785406006860737758, 0, 13, 13, 13, 13, 13, 3443371355913042858, 3308720764172433738, 3753820663449627434, 3718310836267092002, 2831233959541602394, 0, 3637246608589977386, 4339464965778830594, 0, 3002885429671227694, 3002529931461046278, 2399125581648648218, 0, 13, 13, 13, 3093106534313825850, 2733504659858289254, 3619922138278949854, 3165525233347026950, 2525944241494003718, 2651781112153502622, 2526226320530829318, 0, 3511479960386662718, 3327026215134426054, 2976225037956149382, 4015962575106674694, 3137822964283813894, 5, 5, 3781213445005733894, 1, 3656347626698346502, 2562117881554386950, 0, 0, 0, 13, 4204303772490925890, 0, 4609047917749507070, 0, 0, 13, 4295185006376386990, 3354078876696526854, 4609786431053259206, 3601368091861786630, 3093537661950292138, 0, 4060356951512535046, 1, 4311943002481762310, 1, 1, 1, 1, 3924537897551200262, 1, 0, 3465349686524912354, 3037053434074532018] ++ suffix496
private def suffix398 : List ℕ := [944731185406813882, 2794888195331410746, 0, 0, 0, 13, 13, 13, 13, 0, 0, 0, 9, 0, 9, 3334115277168478586, 9, 13, 0, 3459899347256592906, 3463379529191152442] ++ suffix419
private def suffix361 : List ℕ := [754737556197996506, 0, 2631224354256939690, 1749826039242038098, 0, 9, 2171681944713690558, 5, 2262858713272425854, 9, 2577643962500127974, 1623971504758726478, 9, 1875925922276712246, 9, 0, 9, 9, 9, 2874546745634413234, 9, 9, 9, 9, 2298938299526200478, 13, 3108628776867724058, 1831619632105004822, 2650614679479417834, 0, 0, 2892949175257800662, 3369622006847774718, 2632126107096629246, 3617569443527810110, 2732181244350570294, 3010779504073169942] ++ suffix398
private def suffix336 : List ℕ := [0, 2703452809531166094, 0, 13, 3547297391959477750, 13, 0, 2965339288853778430, 2721635599656529918, 13, 3189371149806694398, 3389232124889026558, 3591490084288900870, 3064472395714379774, 3618659898627280206, 3689952679994253310, 2606256074056896510, 2407649932171317246, 13, 2749729054165110614, 0, 13, 3707764322493697110, 13, 2687320774189272430] ++ suffix361
private def suffix335 : List ℕ := [13] ++ suffix336
private def suffix334 : List ℕ := [1894775201365085446] ++ suffix335
private def suffix322 : List ℕ := [0, 13, 9, 2640463988426500786, 13, 13, 9, 3109251766061255114, 9, 13, 13, 13] ++ suffix334
private def suffix321 : List ℕ := [2641625072830711842] ++ suffix322
private def suffix320 : List ℕ := [13] ++ suffix321
private def suffix319 : List ℕ := [1984504146598931910] ++ suffix320
private def suffix318 : List ℕ := [1133702195968998370] ++ suffix319
private def suffix317 : List ℕ := [13] ++ suffix318
private def suffix316 : List ℕ := [13] ++ suffix317
private def suffix315 : List ℕ := [1498415174959882238] ++ suffix316
private def suffix314 : List ℕ := [8440418119319478] ++ suffix315
private def suffix313 : List ℕ := [1669916276544949894] ++ suffix314
private def suffix312 : List ℕ := [521973361767173326] ++ suffix313
private def suffix279 : List ℕ := [0, 2388460321473789570, 2847612930656464894, 1595780525891526094, 2631032225869119486, 1956708734082025850, 3171748005579689462, 9, 2999781213579591678, 746198967621520790, 1965909376805695486, 709502857556418302, 1902341159633502206, 13, 13, 9, 2019293046664138750, 223, 223, 1983459890076588930, 2901442095447285606, 3551066324288415914, 3842889903215504734, 2163532957233895786, 3472773961840861014, 764684000375438630, 2218348596369387518, 1079000792247049606, 2109656542327791614, 1480391260049819978, 13, 1398729406440839898, 2298701122003173374] ++ suffix312
private def suffix253 : List ℕ := [0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1317955644427237082, 9, 9, 9, 9, 9, 9, 9, 701511555506980954, 9, 9, 9] ++ suffix279
private def suffix233 : List ℕ := [0, 13, 13, 223, 3365917360817970306, 13, 13, 13, 13, 2390289907205408354, 13, 235, 231, 13, 3565126878167320238, 13, 13, 1507751506485701018, 13, 13] ++ suffix253
private def suffix213 : List ℕ := [0, 13, 13, 9, 1043639386062775930, 9, 13, 9, 13, 1089269367723983310, 1472206495443337902, 9, 1291553239214064826, 13, 9, 1669710111601632022, 13, 9, 603091035595294378, 13] ++ suffix233
private def suffix183 : List ℕ := [0, 1335240438231228414, 2361612456831082494, 5, 1699661292912726014, 2541606461886222334, 1604999294446739006, 2424179333423071230, 673905454296547326, 1, 1, 457942941521805310, 1866804724067905534, 718484363729256446, 1704729430766657070, 2559903056557211646, 5, 5, 223, 223, 5, 2631521130116030350, 800235242878312446, 1965999050680287230, 5, 1, 521376241329250302, 2056123261675122686, 5, 2010639481119784958] ++ suffix213
private def suffix159 : List ℕ := [0, 304769517815830874, 403602375836703926, 5, 9, 691832262589225578, 9, 9, 7777519621807334, 9, 25918920742378378, 9, 5, 5, 5, 9, 935229321973496106, 5, 5, 8037287959067806, 5, 9, 233269556561918594, 5] ++ suffix183
private def suffix126 : List ℕ := [0, 223, 2713753555757920254, 223, 223, 223, 2902913012693110174, 223, 223, 972016663952698598, 1966753628440743790, 440416433207848958, 1849185942923784190, 13, 13, 863675186977787198, 1948396182978211838, 231, 231, 223, 231, 231, 231, 223, 231, 1017483668608117926, 2174240268267106262, 521886069999857662, 2029506055819055102, 1535001801930729930, 13, 891180569882979574, 2173848980408995838] ++ suffix159
private def suffix96 : List ℕ := [0, 8520154205799986, 8818366208854370, 125086726309914610, 8045508644600746, 467772619146683538, 756072581914232490, 539320782817904210, 512360160704284874, 8502282419365826, 8747842451958338, 8151035824081138, 8229757952461730, 13, 26332092302157722, 8448956381932058, 161871549242664098, 432342007304316794, 323394944142997194, 53548127528999538, 675088044824527630, 855679685519270986, 737620187378148634, 782840437748573962, 153118366282967330, 8371127253731362, 8546627829746434, 621342824791050002, 206590688599033482, 8853740045486314] ++ suffix126
private def suffix95 : List ℕ := [1650833154029358430] ++ suffix96
private def suffix94 : List ℕ := [809055865857002566] ++ suffix95
private def suffix93 : List ℕ := [998154650485305342] ++ suffix94
private def suffix92 : List ℕ := [1354211304216374750] ++ suffix93
private def suffix91 : List ℕ := [350291218260962486] ++ suffix92
private def suffix90 : List ℕ := [2235148818147798574] ++ suffix91
private def suffix89 : List ℕ := [1524328629727070786] ++ suffix90
private def suffix88 : List ℕ := [2416146023104932634] ++ suffix89
private def suffix87 : List ℕ := [1632950697460959506] ++ suffix88
private def suffix86 : List ℕ := [1722240876371845118] ++ suffix87
private def suffix85 : List ℕ := [709511773908909326] ++ suffix86
private def suffix63 : List ℕ := [0, 1133244651162832446, 2226995068712882174, 916571273824169982, 13, 13, 1042680078219464406, 2235518646722490366, 1228110514222616118, 2443326317633654782, 1060888978071744510, 2280766646465163262, 1705307357081070346, 13, 1133015953557204702, 2469837923133165566, 926681600658984198, 13, 350067200639307774, 1, 836350124012948838, 13] ++ suffix85
private def suffix62 : List ℕ := [124812170211941662] ++ suffix63
private def suffix61 : List ℕ := [0] ++ suffix62
private def suffix60 : List ℕ := [386787385827243734] ++ suffix61
private def suffix20 : List ℕ := [0, 1273340025507629394, 0, 13, 13, 13, 1732636817480620802, 13, 13, 13, 0, 13, 81060738607383626, 855362879081154330, 558301226722210502, 13, 13, 1044830971820320098, 1490423203266425750, 0, 13, 13, 1886062669802355274, 2867271243104787830, 13, 13, 13, 13, 2363734501004695378, 3182910244870814314, 2093676853111871810, 3110659428826807454, 2372539390748735218, 3200678353387723314, 1571197724088367586, 13, 13, 13, 13, 13] ++ suffix60
private def suffix19 : List ℕ := [1426704306062853850] ++ suffix20
private def suffix18 : List ℕ := [2722056547015174666] ++ suffix19
private def suffix14 : List ℕ := [0, 232225660442430614, 1479142213922868798, 13] ++ suffix18
private def suffix13 : List ℕ := [493338386206231122] ++ suffix14
private def suffix10 : List ℕ := [0, 13, 13] ++ suffix13
private def suffix9 : List ℕ := [1061248631214606666] ++ suffix10
private def suffix8 : List ℕ := [0] ++ suffix9
private def suffix7 : List ℕ := [0] ++ suffix8
private def suffix5 : List ℕ := [0, 0] ++ suffix7
private def suffix3 : List ℕ := [13, 13] ++ suffix5
private def suffix1 : List ℕ := [3263834301810698898, 3011148938199296674] ++ suffix3
private def suffix0 : List ℕ := [21] ++ suffix1

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_9.v).add v.v) T1_0 T2_9 v L4 L5

private noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_9.v).add T3_0.v).add v.v) T1_0 T2_9 T3_0 v L5

private theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix1 := by decide +kernel

private theorem ok_root_0_1 : run_root_0 T4_1 suffix1 = some suffix1 := by decide +kernel

private theorem ok_root_0_2 : run_root_0 T4_2 suffix1 = some suffix1 := by decide +kernel

private theorem ok_root_0_3 : run_root_0 T4_3 suffix1 = some suffix1 := by decide +kernel

private theorem ok_root_0_4 : run_root_0 T4_4 suffix1 = some suffix1 := by decide +kernel

private theorem ok_root_0_5 : run_root_0 T4_5 suffix1 = some suffix3 := by decide +kernel

private theorem ok_root_0_6 : run_root_0 T4_6 suffix3 = some suffix5 := by decide +kernel

private theorem ok_root_0_7 : run_root_0 T4_7 suffix5 = some suffix7 := by decide +kernel

private noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_0.v).add T4_8.v).add v.v) T1_0 T2_9 T3_0 T4_8 v

private theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix7 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix7 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix7 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix7 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix7 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix7 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix7 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix7 = some suffix8 := by decide +kernel

private theorem ok_root_0_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.l T4_8.l T5_8.l suffix9 = some suffix10 := by decide +kernel

private theorem ok_root_0_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.l T4_8.l T5_8.r suffix10 = some suffix13 := by decide +kernel

private theorem ok_root_0_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.l T4_8.r T5_8.l suffix13 = some suffix14 := by decide +kernel

private theorem ok_root_0_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.l T4_8.r T5_8.r suffix14 = some suffix18 := by decide +kernel

private theorem ok_root_0_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.r T4_8.l T5_8.l suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_0_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.r T4_8.l T5_8.r suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_0_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.l T3_0.r T4_8.r T5_8.l suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_0_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.l T3_0.r T4_8.r T5_8.r suffix18 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.l T4_8.l T5_8.l suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.l T4_8.l T5_8.r suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.l T4_8.r T5_8.l suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.l T4_8.r T5_8.r suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.r T4_8.l T5_8.l suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.r T4_8.l T5_8.r suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_9.r T3_0.r T4_8.r T5_8.l suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_9.r T3_0.r T4_8.r T5_8.r suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_0_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.l T4_8.l T5_8.l suffix19 = some suffix20 := by decide +kernel

private theorem ok_root_0_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.l T4_8.l T5_8.r suffix20 = some suffix60 := by decide +kernel

private theorem ok_root_0_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.l T4_8.r T5_8.l suffix60 = some suffix61 := by decide +kernel

private theorem ok_root_0_8_8_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.l suffix62 = some suffix63 := by decide +kernel

private theorem ok_root_0_8_8_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.r suffix63 = some suffix85 := by decide +kernel

private theorem ok_root_0_8_8_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.l suffix85 = some suffix86 := by decide +kernel

private theorem ok_root_0_8_8_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.r suffix86 = some suffix87 := by decide +kernel

private theorem ok_root_0_8_8_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.l suffix87 = some suffix88 := by decide +kernel

private theorem ok_root_0_8_8_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.r suffix88 = some suffix89 := by decide +kernel

private theorem ok_root_0_8_8_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.l suffix89 = some suffix90 := by decide +kernel

private theorem ok_root_0_8_8_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.r suffix90 = some suffix91 := by decide +kernel

private theorem ok_root_0_8_8_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.l suffix91 = some suffix92 := by decide +kernel

private theorem ok_root_0_8_8_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.r suffix92 = some suffix93 := by decide +kernel

private theorem ok_root_0_8_8_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.l suffix93 = some suffix93 := by decide +kernel

private theorem ok_root_0_8_8_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.r suffix93 = some suffix94 := by decide +kernel

private theorem ok_root_0_8_8_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.l suffix94 = some suffix94 := by decide +kernel

private theorem ok_root_0_8_8_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.r suffix94 = some suffix94 := by decide +kernel

private theorem ok_root_0_8_8_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.l suffix94 = some suffix95 := by decide +kernel

private theorem ok_root_0_8_8_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.r suffix95 = some suffix96 := by decide +kernel

private theorem ok_root_0_8_8_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.l suffix96 = some suffix126 := by decide +kernel

private theorem ok_root_0_8_8_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.l T5_8.r.r suffix126 = some suffix159 := by decide +kernel

private theorem ok_root_0_8_8_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.l suffix159 = some suffix183 := by decide +kernel

private theorem ok_root_0_8_8_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.l T4_8.r.r T5_8.r.r suffix183 = some suffix213 := by decide +kernel

private theorem ok_root_0_8_8_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.l suffix213 = some suffix233 := by decide +kernel

private theorem ok_root_0_8_8_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.l T5_8.r.r suffix233 = some suffix253 := by decide +kernel

private theorem ok_root_0_8_8_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.l suffix253 = some suffix279 := by decide +kernel

private theorem ok_root_0_8_8_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.l T3_0.l.r T4_8.r.r T5_8.r.r suffix279 = some suffix312 := by decide +kernel

private theorem ok_root_0_8_8_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.l suffix312 = some suffix313 := by decide +kernel

private theorem ok_root_0_8_8_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.l T5_8.r.r suffix313 = some suffix314 := by decide +kernel

private theorem ok_root_0_8_8_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.l suffix314 = some suffix315 := by decide +kernel

private theorem ok_root_0_8_8_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.l T4_8.r.r T5_8.r.r suffix315 = some suffix316 := by decide +kernel

private theorem ok_root_0_8_8_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.l suffix316 = some suffix317 := by decide +kernel

private theorem ok_root_0_8_8_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.l T5_8.r.r suffix317 = some suffix318 := by decide +kernel

private theorem ok_root_0_8_8_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.l suffix318 = some suffix319 := by decide +kernel

private theorem ok_root_0_8_8_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_9.l.r T3_0.l.r T4_8.r.r T5_8.r.r suffix319 = some suffix320 := by decide +kernel

private theorem ok_root_0_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.l T4_8.r T5_8.r suffix61 = some suffix320 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_9.l T3_0.l T4_8.r T5_8.r suffix62 = some suffix320
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix96)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix91)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix63)
            · exact ok_root_0_8_8_b19_b0
            · exact ok_root_0_8_8_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix86)
            · exact ok_root_0_8_8_b19_b2
            · exact ok_root_0_8_8_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix89)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix88)
            · exact ok_root_0_8_8_b19_b4
            · exact ok_root_0_8_8_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix90)
            · exact ok_root_0_8_8_b19_b6
            · exact ok_root_0_8_8_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix92)
            · exact ok_root_0_8_8_b19_b8
            · exact ok_root_0_8_8_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
            · exact ok_root_0_8_8_b19_b10
            · exact ok_root_0_8_8_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
            · exact ok_root_0_8_8_b19_b12
            · exact ok_root_0_8_8_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix95)
            · exact ok_root_0_8_8_b19_b14
            · exact ok_root_0_8_8_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix312)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix213)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix159)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_0_8_8_b19_b16
            · exact ok_root_0_8_8_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
            · exact ok_root_0_8_8_b19_b18
            · exact ok_root_0_8_8_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix253)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix233)
            · exact ok_root_0_8_8_b19_b20
            · exact ok_root_0_8_8_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix279)
            · exact ok_root_0_8_8_b19_b22
            · exact ok_root_0_8_8_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix316)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix314)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix313)
            · exact ok_root_0_8_8_b19_b24
            · exact ok_root_0_8_8_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix315)
            · exact ok_root_0_8_8_b19_b26
            · exact ok_root_0_8_8_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix318)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix317)
            · exact ok_root_0_8_8_b19_b28
            · exact ok_root_0_8_8_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix319)
            · exact ok_root_0_8_8_b19_b30
            · exact ok_root_0_8_8_b19_b31

private theorem ok_root_0_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.r T4_8.l T5_8.l suffix320 = some suffix320 := by decide +kernel

private theorem ok_root_0_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.r T4_8.l T5_8.r suffix320 = some suffix321 := by decide +kernel

private theorem ok_root_0_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.l T3_0.r T4_8.r T5_8.l suffix321 = some suffix322 := by decide +kernel

private theorem ok_root_0_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.l T3_0.r T4_8.r T5_8.r suffix322 = some suffix334 := by decide +kernel

private theorem ok_root_0_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.l T4_8.l T5_8.l suffix334 = some suffix334 := by decide +kernel

private theorem ok_root_0_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.l T4_8.l T5_8.r suffix334 = some suffix334 := by decide +kernel

private theorem ok_root_0_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.l T4_8.r T5_8.l suffix334 = some suffix334 := by decide +kernel

private theorem ok_root_0_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.l T4_8.r T5_8.r suffix334 = some suffix335 := by decide +kernel

private theorem ok_root_0_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.r T4_8.l T5_8.l suffix335 = some suffix335 := by decide +kernel

private theorem ok_root_0_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.r T4_8.l T5_8.r suffix335 = some suffix335 := by decide +kernel

private theorem ok_root_0_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_9.r T3_0.r T4_8.r T5_8.l suffix335 = some suffix335 := by decide +kernel

private theorem ok_root_0_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_9.r T3_0.r T4_8.r T5_8.r suffix335 = some suffix336 := by decide +kernel

private theorem ok_root_0_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_0.v).add T4_8.v).add T5_8.v) T1_0 T2_9 T3_0 T4_8 T5_8 suffix8 = some suffix336 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_9 T3_0 T4_8 T5_8 suffix9 = some suffix336
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix13)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix10)
            · exact ok_root_0_8_8_b0
            · exact ok_root_0_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
            · exact ok_root_0_8_8_b2
            · exact ok_root_0_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
            · exact ok_root_0_8_8_b4
            · exact ok_root_0_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
            · exact ok_root_0_8_8_b6
            · exact ok_root_0_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b8
            · exact ok_root_0_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b10
            · exact ok_root_0_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b12
            · exact ok_root_0_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix19)
            · exact ok_root_0_8_8_b14
            · exact ok_root_0_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix320)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix60)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
            · exact ok_root_0_8_8_b16
            · exact ok_root_0_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix61)
            · exact ok_root_0_8_8_b18
            · exact ok_root_0_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix321)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix320)
            · exact ok_root_0_8_8_b20
            · exact ok_root_0_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix322)
            · exact ok_root_0_8_8_b22
            · exact ok_root_0_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
            · exact ok_root_0_8_8_b24
            · exact ok_root_0_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix334)
            · exact ok_root_0_8_8_b26
            · exact ok_root_0_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_0_8_8_b28
            · exact ok_root_0_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix335)
            · exact ok_root_0_8_8_b30
            · exact ok_root_0_8_8_b31

private theorem ok_root_0_8_9 : run_root_0_8 T5_9 suffix336 = some suffix361 := by decide +kernel

private theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix361 = some suffix361 := by decide +kernel

private theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix361 = some suffix361 := by decide +kernel

private theorem ok_root_0_8 : run_root_0 T4_8 suffix7 = some suffix361 := by
  have h12 : allH [] run_root_0_8 suffix361 = some suffix361 := rfl
  have h11 := prepend (f := run_root_0_8) ok_root_0_8_11 h12
  have h10 := prepend (f := run_root_0_8) ok_root_0_8_10 h11
  have h9 := prepend (f := run_root_0_8) ok_root_0_8_9 h10
  have h8 := prepend (f := run_root_0_8) ok_root_0_8_8 h9
  have h7 := prepend (f := run_root_0_8) ok_root_0_8_7 h8
  have h6 := prepend (f := run_root_0_8) ok_root_0_8_6 h7
  have h5 := prepend (f := run_root_0_8) ok_root_0_8_5 h6
  have h4 := prepend (f := run_root_0_8) ok_root_0_8_4 h5
  have h3 := prepend (f := run_root_0_8) ok_root_0_8_3 h4
  have h2 := prepend (f := run_root_0_8) ok_root_0_8_2 h3
  have h1 := prepend (f := run_root_0_8) ok_root_0_8_1 h2
  have h0 := prepend (f := run_root_0_8) ok_root_0_8_0 h1
  exact h0

private theorem ok_root_0_9 : run_root_0 T4_9 suffix361 = some suffix398 := by decide +kernel

private theorem ok_root_0_10 : run_root_0 T4_10 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_0_11 : run_root_0 T4_11 suffix398 = some suffix398 := by decide +kernel

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix398 := by
  have h12 : allH [] run_root_0 suffix398 = some suffix398 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

private theorem ok_root_1 : run_root T3_1 suffix398 = some suffix419 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix419 = some suffix496 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix496 = some suffix508 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix508 = some suffix521 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix521 = some suffix533 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix533 = some suffix552 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix552 = some suffix558 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix558 = some suffix642 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix642 = some suffix675 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix675 = some suffix682 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix682 = some suffix888 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_9.v) T1_0 T2_9 L3 L4 L5 suffix0 = some suffix888 := by
  have h12 : allH [] run_root suffix888 = some suffix888 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

def hints : List ℕ := suffix0

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_0 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab00_09
