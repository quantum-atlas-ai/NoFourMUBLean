import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_9.v).add v.v) T1_3 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([925350476286807002, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix3 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([6837565794675410] ++ tail) = some tail from by
      intro tail
      rfl) suffix3
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix3 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3045417675888007746, 3473127316899502690, 7136546722875914, 7075485197666706, 6978569403230722, 0, 2343072024944974370, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix13 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 3833257836943514114, 562293995598779414, 0, 1272780734385363602, 8531590070524114, 197401917289404850, 1471822571195341074, 2307720415167912242, 5, 1408241280009377226, 0, 13, 1911263073503550242, 13, 1533453680396384618, 13, 2829069710471993754, 13, 13, 0, 5, 1714142147940194690, 1299653468281117114, 0, 1821621960489048850, 2559429635775404978, 5, 5, 0, 7814475688951286, 8135360640650246, 7806167893691662, 970292620247932086, 13, 934430880955375070, 1568778789830704462, 13, 13, 484774673361521678, 1191118535013067722, 1884804818863651626, 0, 8592238473915510, 8144474627513806, 5, 5, 5, 476351865504668878, 1209317652158536942, 5, 5, 0, 5, 1920094744685059150, 5, 2802474396692781514, 3378209539940686458, 5, 3252745900375677442, 0, 13, 13, 2270878537445596066, 2612729896409381778, 13, 1992231503854041530, 13, 13, 13, 3071824379961899514, 13, 13, 13, 13, 3054548852243388738, 0, 5, 5, 2136592751393774138, 2430320916979492430, 5, 5, 5, 5, 5, 3189340182797187170, 3351047556615846146, 5, 13, 0, 5, 2873965062715538106, 5, 5, 3458772955998476962, 5, 13, 5, 1776648060517046786, 5, 5, 0, 5, 0, 0, 5, 5, 5, 5, 7259571602901298, 7137950334158834, 0, 0, 21, 7507085919492730, 313365210016979754, 7735800872831202, 313725848909130114, 13, 1308176943102957714, 1956097154708011274, 1344531194893608498, 1191232885761774914, 0, 1015355005286988714, 826810750270655066, 2549925792407099850, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix142 = some suffix245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 3744052593036285962, 0, 287984082105230954, 1080862666916787770, 17, 1966476543451890646, 2156766822509269358, 2318684529065148422, 13, 1480584402902718442, 0, 1052971495348611050, 1876412727059122442, 0, 17, 8601673071160106, 279221520357944098, 8989062251211122, 818419276998994458, 864689137654864106, 585467647676701426, 1071855612077647330, 0, 1587593631292574290, 1821956734429428442, 1841962665529017246, 2417394034430649922, 738264657239743010, 0, 13, 13, 13, 13, 2758239263506794282, 0, 1804215015160645306, 2457795513014830178, 2021385141493962298, 2695399976426665882, 2191392571847714010, 2453564591299502486, 13, 5, 3045915487219410178, 3207548094297540194, 3752448465616377258, 13, 0, 2622436383814985906, 3290860288747906394, 3270334606071581018, 2848478381763306746, 13, 3760936695039285050, 2426063606449005222, 2678920323132243974, 3047621678426235654, 13, 1831561991676762194, 2344576601825622266, 1832076639468635490, 2264162718239254154, 0, 3708999432801360074, 3951446385865267090, 5, 4186759756805964638, 4520245405862073118, 0, 1905020488862946986, 2571149283608761302, 0, 2346030668170925882, 2966714310190962682, 5, 2337366455518454726, 3138964010629841870, 3683924971853190250, 2948708742897603858, 3700700181969245546, 5, 2949504818560155654, 3755359695864348678, 4016822492839547166, 5, 5, 2130043887610238178, 2652153932591142298, 0, 3501912229819717714, 2976111716762392442, 3209947302588323762, 3484371472317684050, 3710214240464804306, 4573640210058842618, 3434542533118531322, 0, 3934566134925406214, 0, 13, 0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix245
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix245 = some suffix263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([9, 2841286742569836550, 2814027641376662310, 3556901226595206354, 9, 3030507742547492870, 3566779741788151814, 4566367414148665910, 4340153813702870474, 4035179672495985030, 3745755932114557034, 4574524418495352838, 3544938543935627270, 3635770977270292486, 3389357518694539270, 3616397556946355030, 4427097923244851206, 3251605642823738914] ++ tail) = some tail from by
      intro tail
      rfl) suffix263
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix263 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1319553222669922438, 2354993893401920374, 3156027438956946722, 3452697743672698506, 4610141110325608598, 2003633847248465926, 2715668805886013494, 3530178335217435022, 3583372639049630994, 4510903808169107462, 2895153119302975494, 2973530906312507398, 3125505661235004318, 3377812467695968262, 3405827439545671686, 3098483453476824226, 0, 1317092008111518686, 17, 2990397027494364594, 2476986034944930710, 2236663784543653894, 2585073489655723842] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix286 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2849645732148627474, 0, 0, 8134266582918842, 927738818247177698, 2832110248262882938, 0, 3665013009794142214, 3682983110845112326, 3119712622885963378, 3538991298871264370, 0, 3326253916884885510, 1, 3763508120109613542, 3690518391000899590, 3980089491806756870, 3574004905085640710, 0, 8723192524166218, 1310544340245312618, 3012816663620629414, 0, 0, 4608852807029424370, 1562745571821466310, 0, 0, 0, 0, 2478941332127167270, 2822839588412207110, 0, 0, 1192358794520664146, 2408454207976764038, 2828267646388041666, 2413937011413335246, 5764848469085518] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_9.v).add T3_8.v).add v.v) T1_3 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix325 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([1949808529828911458, 0, 2173561065931151570, 646629608887679746, 0, 1892887757751990122, 455390534723172986, 1630310931679357106] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_8.v).add T4_1.v).add v.v) T1_3 T2_9 T3_8 T4_1 v

theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_0 ([2336853640305162410] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix334 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_1 ([0, 2913561051750462850, 0, 3164879848962838534, 2858361790339739790, 3246589561252812066, 3755320758545059846, 0, 2948450387548706186, 2615752782555224146, 0, 1786819026366011106, 2715078763178210626, 1106735840085514074, 2301002005552994322, 2336969324410680698, 9, 9, 9, 2111402959193180546, 1526120034928161826, 1642967489152280698, 3057658802249963354, 0, 3882099370055459662, 3274112716153669394, 3746981700848153606, 3971563548876022978, 9, 2769437819190806946, 2949616980067789034, 3765005170126088210, 2904818440071745966, 2381979396260800386, 3283120714095756874, 1904851122883918330, 0, 5, 1859191334905050834, 1507351566305196090, 908625740502891194, 1715252931205282410, 1035498889743571990, 5, 981061368972482842, 17378769287248402, 2570768142400919746, 0, 3129135331818817090, 13, 2777339989995677586, 2805738457742903778, 3435784726305179834, 2516962441245231690, 2364069181910938414, 3381530425266480054, 1886124251371533634, 1940933972048713762, 3057940071730325258, 1328558029292673314, 2715191193925085178, 2192494458593301730, 2652353153822283122, 2895627153804169766, 854951345898124866, 1905018369547859698, 1949896637593678898] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.l T4_1.l T5_2.l suffix402 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.l T4_1.l T5_2.l ([0, 3037680150145740806, 2866208821099286534, 2910612014519873542] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.l T4_1.l T5_2.r suffix406 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.l T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.l T4_1.r T5_2.l suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.l T4_1.r T5_2.l ([4091103789266309126] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.l T4_1.r T5_2.r suffix407 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.l T4_1.r T5_2.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.r T4_1.l T5_2.l suffix408 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.r T4_1.l T5_2.l ([0, 2658514957871583238, 2792968471295979526] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_8_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.r T4_1.l T5_2.r suffix411 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_8_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.r T4_1.r T5_2.l suffix411 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_8.r T4_1.r T5_2.l ([3501760098751655942] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.r T4_1.r T5_2.r suffix412 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_8.r T4_1.r T5_2.r ([3334328061631881222] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.l T4_1.l T5_2.l suffix413 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.l T4_1.l T5_2.l ([0, 1650942157248262830, 2072943792624422918, 3074659155491450886, 4005022730536206342, 2361410274998613446, 1567990913307767014, 0, 1398080473271366038, 1892522143270957062, 3253878685110079494, 3090817289007570950, 1103, 1103, 3027533694931865606, 1103, 1103, 2598231154233611690, 3956079834169340606, 1103, 1103, 1103, 1103, 2153910795085754374, 465836144521638798, 1098049998873834746, 1506342975049822286, 1103, 1103, 1103, 0, 2243442231907446790, 3036347766770786310, 2144143155119108102, 3000125404341977094, 2999914495786885126, 3554517035272630958, 2162201778738933766, 4392388489459527890, 1039, 1103, 2062911515215097862, 1103, 2918884998409691142, 2369745031024267270, 906252245538959510, 2072899198951755782, 2351757286905565190, 1103, 1378540679960678406, 1892539726938279942, 2243494999883976710, 9, 1461202570675246090, 3213708214087566506, 0, 3380455999607283718, 3807115249484071550, 4319866733259681798, 1039, 1039, 9, 9, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 0, 87252781680817378, 671713641992483270, 1103, 1103, 1103, 7164027167398082, 204223286861436218, 1103, 6064826081867266, 1103, 91, 1103, 203647109415564030, 1103, 6214247994127810, 0, 1103, 1103, 3475003767994893694, 3906931921530872802, 1103, 1103, 1103, 1103, 1103, 1103, 9, 1039, 1103, 1103, 1103, 1103, 9, 7445373203036090, 9, 3357625103528489654, 1103, 1103, 1103, 1103, 9, 9, 9, 1103, 1103, 1103, 1103, 0, 3667248200764355338, 1039, 1039, 1039, 1103, 1103, 1039, 1039, 1039, 1039, 1039, 1039, 91, 91, 1039, 91, 267590091893896202, 771003802621833422, 1039, 1039, 1103, 671827802357494094, 1039, 1039, 7331118499674170, 1039, 1039, 1039, 1103, 1039, 1039, 1039, 1669202164322398478, 2055518024013197318, 9, 1984587156701351942, 357899544144377018, 1336573661946574402, 1272613641249616270] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.l T4_1.l T5_2.r suffix582 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.l T4_1.l T5_2.r ([0, 3054727734932201478, 2919184331231354886, 3802326709775544606, 1603474979632493102, 0, 2153010084894134278, 1039, 1039, 2053728626044850182, 2386915653453877270, 1039, 1039, 1039, 2215867154676379654, 1039, 1039, 91, 2134714366152503398, 91, 1039, 1039, 1315358567103664134, 1039, 1039, 1039, 1039, 1039, 1039, 1333241187443273734, 1039, 1039, 3062710752489603078, 1902000469592952838] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.l T4_1.r T5_2.l suffix616 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.l T4_1.r T5_2.l ([0, 4016152400240508934, 3627713196823347206, 4601813192046428166, 4051376519205953542, 4326011711434781030, 0, 3743680570780377094, 3761532121502867462, 3563119020618448902, 4392338929062232118, 1039, 1039, 4609065778574688566, 1039, 4608837365538791766, 1039, 4608951240554660222, 1039, 3126621803211628550, 3154070114046533638, 1039, 4032552769270464518, 1039, 3054806135772889094, 1039, 4032394285195436038, 1039, 4610722870218522830, 4177353665606254598, 3611488422681863602, 4439337632020963334, 4602675293547250802, 4610574809172558222, 0, 3301073539718351514, 1039, 4413523336212007386, 4610828748962498314, 1103, 1103, 4269117782979930554, 4610696558727563050, 9, 1039, 9, 1039, 1103, 1039, 3557839887578295406, 1039, 2372972239955184002, 2787461761117996394, 3692948099838879962, 4611427028688266442, 2237952057445640594, 2580427861956744378, 3728976570641746138, 4611294718286603442, 9, 1039, 9, 1039, 1985495709442501490, 1039, 2868622692957424538, 1039, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 4557638498846016826, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 4609900925708076122, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 3200865198192697350, 1, 2903512947478573062, 2884575458264801286, 3700816507646484486, 1, 2931331113855747122, 3200795456161243142, 4008200851144606262, 3899015422286159878, 2535225152232436762, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 871274194292175182, 1039, 1, 1039, 1039, 1039, 1039, 1039, 3774013108258382502, 3772865867971715078] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.l T4_1.r T5_2.r suffix778 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.l T4_1.r T5_2.r ([0, 1, 3451211001157345286, 3834473885309476870, 3879537119514861574, 4357393067927969798, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 3635423677641752582, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 4041332051714719750, 1, 1, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1, 3483668472148525062, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_8_1_2_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix850 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l ([0, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_8_1_2_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix852 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r ([1198334855302083334] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_8_1_2_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix853 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_8_1_2_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix870 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r ([0, 1103, 1103, 2972699349784289286, 1103, 1103, 2909587313630478510, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 2261456329987371014, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_8_1_2_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix895 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_8_1_2_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix896 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r ([914247203080369370] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_8_1_2_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix897 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_8_1_2_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix903 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_8_1_2_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix917 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_8_1_2_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix932 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 1103, 1103, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_8_1_2_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix957 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_1_2_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix990 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1103, 1039, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 1103, 1103, 1039, 1103, 1103, 1103, 1103, 1103, 1103, 1039, 1039, 1103, 1103, 1103, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_1_2_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1023 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_8_1_2_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1028 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_8_1_2_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1044 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_8_1_2_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1071 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 635, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_8_1_2_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix1104 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_8_1_2_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix1104 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_8_1_2_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix1104 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l ([1209430116283708190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_8_1_2_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix1105 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r ([1514637485534081054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_8_1_2_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1106 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_8_1_2_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1106 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_8_1_2_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_8_1_2_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1107 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r ([1140548205126087262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_8_1_2_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1108 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l ([7260251950454858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_8_1_2_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1109 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r ([6319551876666866] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_8_1_2_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1110 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 5, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_8_1_2_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1127 = some suffix1154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1039, 1103, 1103, 1103, 1103, 60380305634096194, 447039023655940598, 1103, 1103, 1103, 6328434162586810, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1154
  | decide +kernel

theorem ok_root_8_1_2_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1154 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_8_1_2_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1155 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r ([6116932935464746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_8_1_2_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1156 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l ([124572847333963802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_8_1_2_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1157 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_8.r T4_1.l T5_2.l suffix849 = some suffix1177 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.r T3_8.r T4_1.l T5_2.l suffix850 = some suffix1177
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_8_1_2_b12_b0
            · exact ok_root_8_1_2_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
            · exact ok_root_8_1_2_b12_b2
            · exact ok_root_8_1_2_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_8_1_2_b12_b4
            · exact ok_root_8_1_2_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
            · exact ok_root_8_1_2_b12_b6
            · exact ok_root_8_1_2_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_8_1_2_b12_b8
            · exact ok_root_8_1_2_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_8_1_2_b12_b10
            · exact ok_root_8_1_2_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
            · exact ok_root_8_1_2_b12_b12
            · exact ok_root_8_1_2_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_8_1_2_b12_b14
            · exact ok_root_8_1_2_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_8_1_2_b12_b16
            · exact ok_root_8_1_2_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_8_1_2_b12_b18
            · exact ok_root_8_1_2_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_8_1_2_b12_b20
            · exact ok_root_8_1_2_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
            · exact ok_root_8_1_2_b12_b22
            · exact ok_root_8_1_2_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_8_1_2_b12_b24
            · exact ok_root_8_1_2_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
            · exact ok_root_8_1_2_b12_b26
            · exact ok_root_8_1_2_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_8_1_2_b12_b28
            · exact ok_root_8_1_2_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
            · exact ok_root_8_1_2_b12_b30
            · exact ok_root_8_1_2_b12_b31

theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.r T4_1.l T5_2.r suffix1177 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_8.r T4_1.l T5_2.r ([0, 1918541325929902750, 2765393415539740678, 2476986851306713694, 0, 1270023546667102534, 17, 1103, 17, 410496067419476958, 91, 1423145933972320678, 1103, 91, 1423145822303105606, 590209044640133438, 1103, 239552795550561134, 725325829524738438, 1103, 671185877027574230, 2053649477833466854, 0, 1103, 2332872389163991238, 1039, 2954403905794670622, 1103, 2287836315547296110, 1103, 2891318257911529662, 91, 91, 91, 91, 91, 91, 91, 91, 1157530356023095302, 1720400852800688134, 1039, 1039, 1103, 1666340004931465390, 1103, 2269857127330877446, 1103, 1197966141666578462, 1039, 1039, 1103, 1161937250149896414, 91, 1039, 2774225135164129694, 0, 1103, 1103, 1103, 1103, 1583, 1103, 1583, 1103, 1103, 617028332356956710, 1103, 1583, 17, 0, 1103, 17, 1103, 2819260577940693374, 1103, 1583, 1103, 1583, 91, 91, 91, 91, 1103, 1103, 1103, 1103, 1103, 1630311130569494878, 1103, 2197764293069508774, 1103, 17, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 2485994496985850822, 2036523033790189574, 1576452292209455110, 374528808591553334, 0, 635456001117515958, 1039, 1828874014126600198, 1103, 1103, 1702597380101582854, 185641489877955286, 626378579126481078, 1039, 1039, 1103, 536245013948895526, 1039, 1039, 698620539043836038, 1039, 1039, 5739259742827526, 1103, 617503158104486030, 1991074149509148678, 40980866951804090, 0, 1103, 1103, 1567287167157866502, 1103, 1103, 1495203124686139574, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 509372777984160030, 1103, 1103, 1103, 1585275254412407062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_8_1_2_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.l suffix1332 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.l ([0, 4375123900705948118, 4131085921102028870, 4608950742556762558, 1103, 4608844957663289918, 1103, 1103, 4285984292856202874, 4609601455125021706, 1103, 1103, 13, 1103, 3171837629783023622, 4149443341318488070, 3126577161623908358, 1103, 1103, 4196114610373338194, 4609513554643779686, 1103, 1103, 3934606765083223290, 4420168693240381766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_8_1_2_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.r suffix1357 = some suffix1388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_2.l.r ([0, 3725388846534697078, 3527002176828670062, 4284208445871112454, 3977687113970852046, 3617258371933495622, 3459404116053672214, 4194101157282488774, 3923617427084140918, 1103, 3680168441545089126, 4608836685346365918, 4275060779710832902, 1103, 1103, 4608730909051224662, 4175950689913987526, 3090417007190679558, 3054177370294181894, 3797758581523496966, 3054185805752745990, 3026971003196350470, 3752634495562866814, 1103, 2973182997167923206, 4050241360612352006, 3725573744750845958, 1103, 1103, 4050082812129583166, 3698437669054201942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1388
  | decide +kernel

theorem ok_root_8_1_2_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.l suffix1388 = some suffix1389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.l ([3907681924342465518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1389
  | decide +kernel

theorem ok_root_8_1_2_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.r suffix1389 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_2.l.r ([4447410467990003718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_8_1_2_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.l suffix1390 = some suffix1391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.l ([3064963436433708354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1391
  | decide +kernel

theorem ok_root_8_1_2_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.r suffix1391 = some suffix1392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_2.l.r ([3635583850630213814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1392
  | decide +kernel

theorem ok_root_8_1_2_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.l suffix1392 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.l ([3475037293094774242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_8_1_2_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.r suffix1393 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_2.l.r.v) T1_3.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_2.l.r ([3987849517107438326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_8_1_2_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.l suffix1394 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_2.l.l.v) T1_3.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_2.l.l ([0, 1103, 1103, 4070616352129591706, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 1103, 635, 1103, 1103, 3783019336916822250, 4042952965307232914, 1103, 1103, 1103, 1103, 1103, 1103, 2877770367707540466, 1103, 1103, 635, 1103, 635] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
