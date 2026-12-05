import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_11.v).add v.v) T1_0 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 4608085625036336542, 1, 1, 3563889232875703130, 4608442484910655650, 4609264022957893346, 0, 3501859210652821538, 0, 3951927515279482878, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix13 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2801246648743808518, 3617844750941342742, 4428535951368694586, 1, 2972383133294980822, 3180731687116319974, 3483167538750442106, 4608768060611315714, 4609295484176793710, 3278627718684532126, 0, 9, 9, 4340161871834718214, 0, 9, 0, 4610583878747358086, 4608546771490576346, 4145239487618292510, 0, 0, 0, 4049585056526629502, 4009510223188537202, 0, 0, 3532147354402552262, 9, 1966386377740725614, 0, 0, 0, 9, 1704562310928739702, 2875841459240274914, 1263500489443352574] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix50 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2693159734196390998, 3098484042902498862, 9, 3062454714544680062, 3377706970481684166, 0, 9, 0, 0, 0, 1096480390189980450, 5958593450409222, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix65 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2164237731313142250, 0, 0, 2972381829944298306, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix72 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3054772395247716674, 9, 2317571504049186674, 0, 0, 450261978548228102, 927738818247177698, 1905018712666667282, 2355017572513208482, 3599101786657520498, 3116497713277138754] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3422744277432985850, 3243924155122788066, 2920905411667009686, 3072972207495145186, 2803970151130406958, 2228374766785208326, 2354993893401920374, 2660710326956001026, 2877296001456059842, 3251605831492719502, 17, 3008411613014945166, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix96 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([13, 13, 3378702472576082406, 13, 2588298746552386446, 2183356980093609682, 3234587284424581950, 2722675785094873094, 2750471635732676614, 2814027641376662310, 2750615992599340682, 3237550385277689862, 3192118109274604634, 3017418392508324170, 2972382327775213722, 2603087819243752122, 2251807644705041686, 17, 2522842224646057262, 9, 1, 2630109837020720878, 13, 2289890860732328714] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix120 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([701017482269301402, 3046443253135496426, 2218686918986602298, 1161172237152164042, 3109414182963331078, 0, 13, 3510815390854627430, 3001266519071201186, 3617846251632759970, 13, 13, 3047243241798615046, 2587357566086551250, 3298680016649048742, 13, 3037154578410185646, 0, 2264162718239254154, 3047621678426235654, 2417394034430649922, 2344576601825622266, 0, 3270334606071581018, 2848478381763306746, 3760936695039285050, 3290860288747906394, 13, 2622436383814985906, 0, 1821956734429428442, 1587593631292574290, 2758239263506794282, 1876412727059122442, 1832076639468635490, 2678920323132243974, 1841962665529017246, 1831561991676762194, 738264657239743010, 0, 2453564591299502486, 5, 3752448465616377258, 2695399976426665882, 2191392571847714010, 13, 13, 3207548094297540194, 2457795513014830178, 2021385141493962298, 3045915487219410178, 1804215015160645306, 0, 1071855612077647330, 585467647676701426, 279221520357944098, 818419276998994458, 8601673071160106, 864689137654864106, 8989062251211122, 17, 2426063606449005222, 13, 0, 13, 13, 13, 13, 1052971495348611050, 0, 909725613786843490, 386965639864289786, 0, 4275160630993346566, 3474442662857916422, 1, 0, 3592363204357373958, 3146814270250451878, 0, 4130020757530461826, 4607375534767227830, 3987616056510078982, 4607331726729323350, 4610344610445939166, 4608096290753134894, 4058051124473594954, 3459758468689446282, 4508754134147268870, 0, 3500264476997412842, 4607613354903716922, 9, 2876211655357670150, 3745018879109443590, 3998659503708095706, 3318901111444113374, 4610550098660750130, 4097711100346213826, 2514965615402682170, 9, 3527967479327261542, 9, 4221723420588752902, 0, 21, 9, 4536667003010351110, 4456182691035807750, 21, 4311426276766502918, 9, 3555165291151614910, 2587726132378232618, 3308117217365353682, 3020625392301432838, 2832428531452772358, 0, 3326562166058541062, 4608140452310737070, 4392948519948058630, 4104822447371804678, 3191147373652127750, 4238546953499050382, 3331529024816083230, 3951410659935944710, 3435994592192135174, 1, 1, 3128325352064368646, 1, 0, 2427289042332954630, 17, 3200838878406791174, 2598416199167086598, 2706662393321505182, 2841769652043560586, 4611649185514311746, 3625395587623449702, 2111030521104659366, 2993594962915463174, 2886772172545381046, 765162240699230226, 3895234758486605830, 1958360681593254854, 17, 2819251676270736186, 17, 3039460194928730118, 3017409342347621374, 1679841175008809222, 2400417657675346602, 2089668703457326474, 2741915850418343942, 1598775283143660350, 3434401906681012230, 0, 3835133633906868230, 3556657763762307078, 3826302047233171462, 3636870409337573382, 3137850356121858054, 3565129070913286150, 3381016975322726406, 3003554062100680710, 1, 2661193409036308486, 3182894101879320582, 0, 13, 2901914646898894066, 3870074140139728902, 1, 2740400786892358278, 1, 13, 0, 1885068254392354554, 1061647921951123610, 2677604791268627358, 9, 1408508991149909362, 377984532536678378, 2462447562762440758, 1283181257042768962, 1570036139852449514, 2236612573111063502, 1417515601994479162, 3317176949979766790, 3191903086384766982, 0, 0, 3616058624365815818, 0, 3934714922506842414, 2373245606034219990, 0, 3157020925704144590, 963689308591781514, 17, 17, 0, 2958861559016042614, 2147871852922139278, 17, 17, 2715667483102774866, 1345941621273446346, 2336566087110313234, 0, 0, 4609225905106681990, 3754332723312508934, 0, 4609603930151240486, 4241314685983326214, 4039012632717186838, 2828278154322136302, 2811859602015038138, 2550273236777417730, 2577901764163611474] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add v.v) T1_0 T2_11 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix342 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix342 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([2362273491849320698, 1624351681758107954] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix344 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3625503252059460962, 0, 5, 3644141940565350450, 3472907916967680466, 3607752735183247338, 3688456528563714482, 5, 3288986430633678610, 5, 13, 3207556891136366226, 3396188917572049122, 0, 5, 0, 5, 5, 5, 5, 13, 2873965062715538106, 3458772955998476962, 5, 0, 5, 1920094744685059150, 5, 3252745900375677442, 5, 3054548852243388738, 1884804818863651626, 3378209539940686458, 2559429635775404978, 5, 0, 5, 5, 13, 5, 3351047556615846146, 2430320916979492430, 5, 5, 5, 3189340182797187170, 2136592751393774138, 5, 5, 0, 5, 5, 1209317652158536942, 8144474627513806, 5, 5, 476351865504668878, 8592238473915510, 5, 5, 5, 1776648060517046786, 0, 13, 13, 13, 2612729896409381778, 13, 13, 13, 1992231503854041530, 3071824379961899514, 2270878537445596066, 13, 13, 13, 13, 0, 1191118535013067722, 7806167893691662, 1568778789830704462, 13, 13, 484774673361521678, 8135360640650246, 934430880955375070, 7814475688951286, 13, 970292620247932086, 2802474396692781514, 1821621960489048850, 0, 837474755761150874, 8478622861413290] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_3.v).add v.v) T1_0 T2_11 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix438 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix438 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix438 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix438 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix438 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix438 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix438 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix438 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([0, 4300964030732227986, 3805549964407544114, 4012716010327221650, 3652427439370262666, 4211648502520164966, 3724907443851892738, 3797211783124665062, 3787535883692398346, 3940657953221371018] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_8_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_8.l suffix449 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_8.l ([0, 3886614628323514442, 3886614860041795882, 4183852151964174106, 3715477679601457586, 3715477799818328698, 3886614387998120210, 3643420814483933482, 3976686912073819954, 3544341202504292922, 3742499397071718634, 4102787479408138098, 4156831001219381386, 4481089556075250906, 4607252004015768890, 3823564122424129922, 5, 4030729481895040986, 4120801517400217730, 3868600573092898642, 3616601604311066722, 4228888294208472322, 4291939006366246234, 3670441889310185762, 3571362946481609274, 3877607291747461018, 3886614636879935554] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_8_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_8.r suffix476 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_3.l T5_8.r ([0, 3733580845555251906, 2946312927378226318, 4246902804084508666, 4174995181051648426, 5, 3904628906657380850, 3877607566406179730, 3090049883157408346, 3823705613768828986, 9, 3368701203264846786, 3679449251094505954, 3413825271551081394, 3533873537129388034, 3102068537124985446, 0, 4201866267190486762, 4610325875819411102, 21, 21, 5, 5, 21, 21, 3958672316180473586, 3787535899304912842, 21, 4300945913353987402, 3769520917585316002, 3607391545580415394, 4066758321201768210, 3994700873033263018, 1267, 1267, 21, 4610413167234368750, 1267, 1267, 21, 4610144869518964262, 1267, 1267, 4607392427494515534, 4610422461032043626, 1267, 1267, 4354988504339916306, 4610118996145337806, 0, 4610391322451797754, 5, 4610123054754998366, 4493403147770796482, 3135006714476931378, 4183852777709225426, 3287636358307076962, 683, 683, 4223820652257220358, 4610879230954591730, 4611402421988656946, 5, 4610606539495970654, 4309173047119583426, 4124830013478500058, 3701649634582841454, 4610972126173214090, 4156323788889872178, 3804520119195932814, 3539115372311484914, 683, 683, 5, 5, 0, 5, 5, 21, 5, 5, 5, 5, 5, 3886614241910868090, 3805549543040231722, 5, 5, 3760513401005914490, 5, 5, 5, 5, 5, 5, 5, 155, 5, 155, 3994700560204577010, 155, 5, 155, 5, 0, 5, 5, 5, 5, 683, 683, 5, 683, 683, 5, 683, 5, 5, 683, 683, 683, 5, 683, 683, 2966121728138864602, 1452424069970816054, 0, 3733492780830426906, 9, 4129809307626005794, 9, 155, 3350686821407779266, 155, 3760514121277966274, 155, 155, 155, 155, 3949665605885601242, 3207222637896271642, 4508111616220963614, 4283116755815932734, 155, 155, 155, 155, 155, 2685218497091028914, 155, 3432516967971525866, 155, 155, 155, 155, 0, 9, 2738663559173540618, 683, 683, 9, 683, 2154299499112646842, 9, 3957603060923037122, 683, 3646916813335378054, 683, 683, 683, 9, 9, 2000851673913846482, 9, 155, 683, 3143767624379358254, 2000878063386156646, 0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 0, 2981391686683114598, 683, 683, 5, 683, 683, 2567482792973044730, 155, 683, 155, 155, 683, 683, 683, 155, 683, 155, 683, 155, 683, 155, 683, 155, 683, 155, 683, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_8_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_3.r T5_8.l suffix716 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_3.r T5_8.l ([0, 21, 21, 3922643244694366106, 21, 4418038847960540762, 21, 4607375251693798062, 4102787127087474154, 4183851988931774018, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_8_3_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l suffix728 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l ([4607199244000535962] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_8_3_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r ([4607384073153332858] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_8_3_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l suffix730 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_8_3_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r suffix731 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_8_3_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l suffix732 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l ([4138815872465676354] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_8_3_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r suffix733 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r ([4210873577979582778] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_8_3_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l suffix734 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_8_3_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_3_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l ([4354989409056179666] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_8_3_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_3_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l suffix738 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_3_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_3_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l suffix739 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l ([3940657806127335482] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_8_3_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r suffix740 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r ([3895622118604654954] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_8_3_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l suffix741 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l ([4174844832132114098] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_8_3_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r suffix742 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.l T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r ([4237895415466035058] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_8_3_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l suffix743 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4607374586577454178, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_3_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r suffix763 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.l T5_8.r.r ([0, 21, 21, 21, 21, 21, 21, 683, 683, 683, 683, 21, 21, 21, 21, 683, 21, 21, 4610501106069525762, 683, 21, 21, 683, 683, 683, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_8_3_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l suffix789 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_8_3_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r suffix790 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.l T4_3.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_8_3_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l suffix791 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3895621333950617850, 21, 21, 21, 21, 21, 21, 21, 21, 21, 683, 21, 21, 4102786710928021530, 4084772329623386298, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_8_3_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r suffix820 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.l T5_8.r.r ([0, 21, 683, 21, 21, 5, 5, 21, 21, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 21, 683, 5, 683, 21, 683, 683, 683, 683, 683, 683, 683, 683, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_8_3_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l suffix853 = some suffix854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix854
  | decide +kernel

theorem ok_root_8_3_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r suffix854 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.l T3_8.l.r T4_3.r.r T5_8.r.r ([0, 21, 21, 21, 683, 21, 683, 21, 21, 21, 21, 683, 683, 21, 683, 683, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_8_3_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l suffix871 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.l ([0, 9, 21, 4129809076049765874, 21, 155, 9, 9, 4607542136633336230, 4607630346139291958, 21, 155, 683, 21, 21, 4607331690999943494, 9, 155, 155, 155, 4607287487548523062] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_8_3_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r suffix892 = some suffix914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.l T5_8.r.r ([0, 9, 683, 683, 683, 683, 683, 683, 683, 683, 4527101745061842950, 683, 683, 683, 683, 683, 9, 9, 683, 683, 683, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix914
  | decide +kernel

theorem ok_root_8_3_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l suffix914 = some suffix915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.l ([4607946580860461414] ++ tail) = some tail from by
      intro tail
      rfl) suffix915
  | decide +kernel

theorem ok_root_8_3_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r suffix915 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.l T4_3.r.r T5_8.r.r ([4608254550765068694] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_8_3_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l suffix916 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.l ([0, 155, 683, 21, 21, 155, 155, 21, 3976686242847180730, 155, 155, 155, 4030729858502960730, 155, 155, 155, 155, 155, 155, 155, 683, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_8_3_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r suffix949 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.l T5_8.r.r ([0, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 155, 683, 683, 683, 683, 683, 683, 683, 155, 683, 683, 683, 155, 683, 155, 683, 155, 155, 155, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_8_3_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l suffix982 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.l ([4607234213859378298] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_8_3_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r suffix983 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.l.r T2_11.l.r T3_8.l.r T4_3.r.r T5_8.r.r ([0, 683, 683, 21, 21, 683, 683, 21, 683, 683, 683, 683, 683, 683, 21, 683, 683, 683, 21, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_8_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_3.r T5_8.r suffix727 = some suffix1015 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_11.l T3_8.l T4_3.r T5_8.r suffix728 = some suffix1015
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_8_3_8_b3_b0
            · exact ok_root_8_3_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_8_3_8_b3_b2
            · exact ok_root_8_3_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
            · exact ok_root_8_3_8_b3_b4
            · exact ok_root_8_3_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_8_3_8_b3_b6
            · exact ok_root_8_3_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_3_8_b3_b8
            · exact ok_root_8_3_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_3_8_b3_b10
            · exact ok_root_8_3_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
            · exact ok_root_8_3_8_b3_b12
            · exact ok_root_8_3_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix742)
            · exact ok_root_8_3_8_b3_b14
            · exact ok_root_8_3_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
            · exact ok_root_8_3_8_b3_b16
            · exact ok_root_8_3_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_8_3_8_b3_b18
            · exact ok_root_8_3_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
            · exact ok_root_8_3_8_b3_b20
            · exact ok_root_8_3_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_8_3_8_b3_b22
            · exact ok_root_8_3_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_8_3_8_b3_b24
            · exact ok_root_8_3_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix915)
            · exact ok_root_8_3_8_b3_b26
            · exact ok_root_8_3_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
            · exact ok_root_8_3_8_b3_b28
            · exact ok_root_8_3_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_8_3_8_b3_b30
            · exact ok_root_8_3_8_b3_b31

theorem ok_root_8_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_8.l suffix1015 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_8.l ([3769908040736709050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_8_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_8.r suffix1016 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_3.l T5_8.r ([0, 3760513581494549234, 5, 3598384174887238322, 3458772861123402790, 3580369639257291546, 5, 5, 5, 5, 5, 3634413040868547314, 3170938171978423454, 3589376890277739402, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_8_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_8.l suffix1031 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_8.l ([4048744069206767722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_8_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_8.r suffix1032 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_3.r T5_8.r ([0, 3886614207735192002, 3922643064833079986, 21, 4102786882315606338, 3751506210500033194, 5, 3814556497808726490, 3877606892583311994, 3751506416105449866, 3697463383575870098, 3886614293190633586, 3913635985225935154, 3652427121508989522, 3625405626739882802, 3724484629555612042, 3742499088085441082, 4120801247001631122, 3967968993301502658, 4354988212801574850, 4526124887030864058, 3877606918763608802, 5, 4012714735694223786, 4111793841714076338, 3886614370801465650, 0, 683, 683, 683, 683, 3544340747724053258, 5, 3688455832678988322, 683, 155, 683, 683, 683, 3440758127808256746, 683, 3598384020235221506, 683, 155, 683, 683, 683, 5, 683, 683, 683, 155, 155, 155, 155, 155, 155, 155, 683, 4138815756610807682, 0, 21, 683, 21, 21, 3841578138371873090, 3778527799372806626, 21, 21, 683, 683, 21, 683, 3751506321641507106, 683, 3904628631637715002, 3850585513317959874, 683, 683, 21, 683, 3976685981407189266, 683, 21, 683, 155, 683, 683, 683, 683, 683, 1099, 683, 3724484707174808162, 3661434406888889282, 3859592545588582714, 3877606969834052154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_8_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_8.l suffix1129 = some suffix1140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_8.l ([0, 3616398821792696554, 13, 13, 3832809570105968106, 13, 3377708436787542546, 3760513881447303034, 3697463735445014578, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1140
  | decide +kernel

theorem ok_root_8_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_8.r suffix1140 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_3.l T5_8.r ([0, 3463276837618600466, 2783893068998970218, 2352211609685805538, 1326410957574105898, 3108477697343743842, 2091714859172940026, 2666764295107308410, 1541845152053882158, 3341899618808424842, 2325014090178267994, 2667507357514885130, 13, 2909949878167685514, 1929110627161533178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_8_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_8.l suffix1155 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_8.l ([4517242364571345822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_8_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_8.r suffix1156 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_3.r T5_8.r ([0, 3778528571067041898, 9, 9, 3977338173774455826, 9, 4607789044644098302, 9, 3958672702199170834, 3234261827661686994, 4409032390142633098, 4274109556334347642, 3499648750352451458, 2559376934453192978, 4129906407496205562, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_8_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_8.l suffix1172 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_8.l ([3751506880036911490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_8_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_8.r suffix1173 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_3.l T5_8.r ([0, 3449765601479781026, 3152528480844766326, 3062456523369430182, 2090523445539651150, 3413736950615276226, 2765562012183944438, 3233663214633884750, 3440758265414613818, 3125515439619185990, 13, 3197564502846745306, 2270641041438133334, 3287636058045225754, 2747318915381722446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_8_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_8.l suffix1188 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_8.l ([3805549749014390794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_8_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_8.r suffix1189 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_3.r T5_8.r ([0, 3625405832261642626, 3481290952987159234, 3787535307136174194, 3733492325945043290, 3562355248927361578, 3472283436558727970, 17, 3616398495693629994, 3481290729716238922, 3697463486563199250, 0, 155, 683, 155, 683, 155, 3098484967950121998, 155, 683, 155, 155, 155, 683, 155, 2891319702424022118, 155, 3161535508259416866, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 3967679283783640938, 0, 3742499448167286850, 683, 1099, 683, 3661434509180946714, 683, 3814556819185535026, 3733492154565691586, 3616398924436162666, 683, 3823564412831262538, 9, 3562355514603571498, 3395722551452338682, 3724485023871281210, 3607391622269790434, 155, 155, 683, 683, 155, 155, 1099, 683, 155, 155, 155, 683, 155, 155, 155, 683, 3598384080456866330, 3422743926732831634, 3742499139608561914, 3670441691389659658, 3526327017930377498, 2882761154686159570, 3823564412948555634, 3535431256791771354, 3472283479475145210, 3161535508452019130, 3643420136391035098, 3463276442909379098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_8_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_3.l T5_8.l suffix1279 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_3.l T5_8.l ([0, 4607190698347853234, 3759053304861037534, 4607752819222799022, 4609934026064060902, 5, 5, 4436053332842706578, 4490307471553861466, 4129809532128794066, 3348989270122959682, 4607340110900003406, 4546691263236059142, 3796542782207097010, 3562540508456688146, 4138816061830043234, 4608998328921858706, 4464112732479689670, 3345262687188685446, 4465461292032090118, 5, 4320326324494276010, 4526337526340277006, 3088655471804944550, 1, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 3922810689353160682, 0, 1095, 1095, 5, 5, 1095, 1095, 1095, 1095, 5, 5, 1095, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 4607287008850277410, 0, 1095, 1095, 1095, 155, 5, 155, 4535131923584620130, 155, 1095, 155, 155, 155, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_8_3_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.l suffix1377 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.l ([0, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_8_3_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.r suffix1396 = some suffix1397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.l.l T3_8.l.l T4_3.l.l T5_8.r.r ([2787466976476272830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1397
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
