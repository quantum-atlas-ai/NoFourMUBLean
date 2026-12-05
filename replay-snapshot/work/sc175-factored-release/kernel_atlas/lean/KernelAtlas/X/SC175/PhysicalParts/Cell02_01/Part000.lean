import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_1.v).add v.v) T1_2 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 0, 1831619252636764818, 1579268139905895410, 359056575629144062, 3954157402169948178, 4610583037449614554, 2011534539522484962, 1453123370176138334, 3407723440309274082, 4240555257277317678, 3619295384735287890, 3646044423875291482, 21, 3979609555255434414, 4501789315839893110, 4456287384334961618, 3699585822891187822] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3449764196380233614, 2855289329262431438, 0, 0, 1453749617183862782, 0, 3988852268380901070, 3502544189216639834, 0, 2300281275679804710, 9, 0, 0, 13, 13, 3925925019545603470, 3907259711213955770, 0, 4196779082284027142, 4547386584073841002, 9, 4610996363194967738, 4484274617001591614, 0, 2515990859101745150, 2480349961408204254, 0, 764110742511246258, 0, 2471400666902530850, 0, 767, 767, 9, 2894862546545272394, 9, 2429240628853340162, 0, 3962222096597347322, 2957678968689969754, 0, 0, 3584027484123260074, 3466678808376795142, 2894682553055896962, 3056825403297591302, 0, 1542984256633376054, 3389761895667303850, 4312894429572440070, 4608644864990437934, 9, 3591843122010933378, 4041525871484889098, 0, 3461001100866325386, 3537386570239830674, 3833695994623012862, 3697867207211044574] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix78 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3341677976213089798, 2792239028327132630, 2296843284857547650, 2630109407939759334, 2035634635511729222, 0, 0, 1462072176838686746, 0, 9, 3127083963586538750, 3135620855332466054, 3180402168635550822] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix91 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1918541143175228886, 1324066215805308766, 842181296698289606] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix94 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 1884337646096332954] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix97 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([9, 0, 0, 2353679092244018498, 2352004034145023154, 2045789655600723130] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix103 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([7584373689281942, 8037639525506590, 2038610808123956630, 0, 0, 0, 3716729605085544446, 0, 3814820649390989310, 3481290420235062614, 4013137074244780030, 3697463193218092454, 3553646682204258302, 3287635374600695198, 3805979764121956350, 3517318800550211062, 3886773213351464710, 3450855409597448190, 3517389688401891326, 0, 3242599588688653138, 3350686091070876506, 17, 3197563381928135626, 3499305247633624066, 3287636099834530250, 3152527758917946574, 2945362227863153354, 0, 3623789239081799182, 0, 3940886034595614206, 4076538110225829886, 3958671159613927158, 4130475640617340614, 3554376984121068742, 3734788438303854502, 3671030559328128758, 3536674000805735726, 0, 3571362540973886354, 3431750433287375910, 3589685111397903282, 3449766063697725834, 9, 3472283357451242814, 3134513574863833810, 3473056850728340574, 3395880707940846330, 0, 0, 0, 3029157721396679022, 2714266069467361614, 0, 2443258376834330630, 2441038038118166806, 2450194500623003798] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add v.v) T1_2 T2_1 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix161 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([6775949217025310] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix162 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([1, 214495617257504766] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix164 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([1867245598332166022, 5, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix168 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([0, 3482964311042113534, 0, 5, 3706470754049859190, 3995606281124691966, 0, 3305649789397290598, 3499304775438626238, 3017420036073901934, 3341925061351649278, 3269621348625452838, 3481291020963872446, 3725958000645511498, 3270667350700990294, 3395721967754985270, 4163007751909285634, 0, 3089529822730694654, 17, 3386758210917281790, 3233592006531813046, 3071744225999462398, 3017419753096679182, 3508522466745364478, 3377707289272774278, 2990485630830964734, 17, 3287731555415158782, 3161534223708278510, 2927707923797762046, 2909333147450855286, 3333004891853885438, 3260613415682084630, 2891670729627127806, 2900326274114604990, 3188872781032329214, 3161534760167862158, 5, 2846397823221080062, 3252178348738977790, 3287635867770875822, 2765613731769643006, 2783232529381289974, 3053826133202595838, 3053448167465619414, 2639847288579088382, 2648362241548361726, 3036110759253770238, 4165836912441080726, 3090747932752747614, 3433592210921102742, 0, 4148297522940510206, 3994700855399505118, 2963385620543791102, 3635150404276756478, 4607707696878655394, 3461080380818331090, 5, 5, 3279657958497065922, 2442014764763717102, 3018874721283350174, 0, 2189171482428022782, 863, 863, 2144390220782084094, 2153177655091625982, 863, 863, 2406640761605987422, 2361306153469615058, 5, 863, 863, 863, 5, 1784234690337873854, 863, 863, 863, 863, 2632910991192495698, 3797404866242944462, 5, 2829407457422351934, 3208263296587145022, 0, 2630418451785547774, 2918991368457195518, 2927576647229329406, 2441663478633668526, 2856319455217319934, 2882752255764086782, 2441733048355323902, 2450353434198552574, 2738908737255460862, 2738513174995529726, 5, 2216527203053838334, 2613195066407624702, 2973522693166472190, 2549696791692918782, 2307114041593593550, 2333972121074368510, 2315597331792146430, 5, 1991791587432087550, 0, 2550958706237905530, 5, 2316700976590887898, 5, 0, 3332671830578555666, 4607336322142717030, 3314657724102363026, 3977302991803388962, 3526943029201715390, 3080469968179350530, 0, 17, 17, 3197563471879056590, 17, 17, 17, 17, 3044441213015821878, 17, 2783233070739828310, 3107491943049309566, 2990398421629422554, 17, 2945361853894504062, 17, 2621103269557169894, 0, 17, 17, 17, 863, 17, 343, 17, 343, 343, 2369121437624045566, 17, 863, 17, 2171068950921703422, 17, 863, 2467980898840604670, 17, 343, 343, 2144064825151598590, 17, 343, 343, 2837275793923296406, 3080470131338438930, 3323665053118585578, 0, 3607391614098778450, 4273922930730182018, 17, 3397784576335581190, 2603837046372236146, 3207187455002851610, 2991032265235228250, 2876132803429273630, 2405405983951240526, 0, 863, 4300945137993770258, 2460210041920264538, 4174843816220268322, 17, 2315896890236869386, 1883296289929051806, 863, 4179348493607363882, 863, 1839355408326850546, 1820131545928179542, 1856045993721282286, 863, 3548844185317295714, 863, 1686127467896707322, 2810483659928447066, 2578912476779254190, 2398539784408571910, 3413825273171059182, 0, 3035434649038425758, 2954369813022821702, 2945855530361371734, 2873701179464207018, 3404747703746168618, 3545964485736928474, 3306886772018258102, 0, 2648125107298635646, 2891319272143417126, 2828268851783601622, 2423411585655094862, 2810466066513174062, 2729322108547345486, 2467980993543540694, 2729189505379168134, 2675146310018731574, 2198064478619746198, 2585074893117579206, 2513017256315039118, 2567262890005549046, 13, 2279859347440352574, 2261677823247805394, 2315175394121322494, 2305851724488224638, 1964493024432496294, 1955309903393316110, 0, 2657299699066391162, 2440959713959660482, 1928226733087378298, 0, 2541582698208688354, 2460368371410859682, 2308934122053047030, 2236823966373638150, 1901983427117194226, 2217165135359777474, 2144940475743451202, 2011740355438842886, 1831676016620490758, 2028849416688900314, 1965596935163655954, 1695538977999690258, 1569227391514294386, 5, 1390573907278303846, 0, 2397300384567977074, 2081890081061504482, 1542117832887531122, 0, 2758123954301886470] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add T4_4.v).add v.v) T1_2 T2_1 T3_7 T4_4 v

theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix422 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_7_4_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_4.l suffix424 = some suffix425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_4.l ([4302092165956231166] ++ tail) = some tail from by
      intro tail
      rfl) suffix425
  | decide +kernel

theorem ok_root_7_4_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_4.r suffix425 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_4.r ([0, 3616398154500493046, 4111794306926931382] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_7_4_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_4.l suffix428 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_7_4_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_4.r suffix428 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_7_4_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_4.l suffix428 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_7_4_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_4.r suffix428 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_7_4_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_4.l suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_7_4_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_4.r suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_7_4_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_4.l suffix429 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_4.l ([0, 3662004325441515518, 3824458800834777086, 3545060955528228862, 3441521861406371838, 3851410321233547262, 3536448876738826238, 4148976938673025022] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_7_4_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_4.r suffix437 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_4.r ([0, 3778605969838444542, 3580368730877939374, 21, 3949663677143313902, 3679596855033090046, 3508310887950028526, 4166081529705705470, 4021720489237778198, 3950014601892057086, 3841576899757518518, 21, 4607354608995679750, 3571678250773999614, 3526325904448008046, 3896121514615312238, 3904768400473779974, 3896121927359033342, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 4589771884109131646, 4607382177811402198, 3441143947175374846, 3422742855563726790, 3896059581396660222, 3931648925884870622, 0, 863, 863, 863, 863, 3134934271054303230, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 4400699336718520318, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_7_4_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_4.l suffix562 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_7_4_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_4.r suffix562 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_4.r ([0, 4292208827491721014, 4608022802710387918] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_7_4_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_4.l suffix565 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_4.l ([4528088248601583614] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_7_4_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_4.r suffix566 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_4.r ([0, 21, 4608326157335252502, 4608410966824425166, 21, 4079109377349042182, 4608723643487591646, 4608306679699503290, 21, 3484754661545299974, 4608581922669895646, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 4257942347454843586, 0, 863, 863, 863, 863, 863, 863, 863, 863, 3827440030654141714, 3539166477440094214, 3665090292285079558] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_7_4_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_4.l suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_7_4_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_4.r suffix619 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_4.r ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_7_4_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_4.l suffix621 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_7_4_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_4.r suffix621 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_4.r ([0, 3387005200972394246, 3877863097537224326, 3063133399491694334] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_7_4_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_4.l suffix625 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_7_4_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_4.r suffix625 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_7_4_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_4.l suffix626 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_7_4_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_4.r suffix626 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_4.r ([3834985500297402146] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_7_4_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_4.l suffix627 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_7_4_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_4.r suffix627 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_7_4_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_4.l suffix627 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_4.l ([0, 3288602479630528510, 3126516616139460606, 3536352402428997630, 3135923788929101822, 3725868049448620030, 2739510942899630078, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_4_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.l suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.l ([3288250953678589950] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_4_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.r suffix637 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.r ([3314824289908977662] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_7_4_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.l suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.l ([3563154681798717214] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_7_4_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.r suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.r ([3553831115253075646] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_7_4_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.l suffix640 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.l ([3459686849932320766] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_7_4_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.r suffix641 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_7_4_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.l suffix670 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.l ([4076723042575470422] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_7_4_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.r suffix671 = some suffix688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix688
  | decide +kernel

theorem ok_root_7_4_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.l suffix688 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.l ([3117175465947336702] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_7_4_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.r suffix689 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.r ([3116771163420545022] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_7_4_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.l suffix690 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.l ([3554032849984319486] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_7_4_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.r suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.r ([3589639769445142526] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_7_4_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.l suffix692 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.l ([0, 863, 863, 863, 863, 863, 863, 863, 863, 1231, 863, 863, 863, 863, 863, 863, 863, 1231, 863, 863, 863, 863, 863, 1231, 863, 1231, 863, 1231, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_7_4_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.r suffix723 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_7_4_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.l suffix756 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.l ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 1231, 863, 1231, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_7_4_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.r suffix778 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_7_4_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.l suffix811 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.l ([2928315218051477502] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_7_4_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.r suffix812 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_4.r.r ([2927910932687777790] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_7_4_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.l suffix813 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_7_4_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.r suffix814 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_4.r.r ([3189382996790521494] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_7_4_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.l suffix815 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.l ([2892739729487527934] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_7_4_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.r suffix816 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_4.r.r ([2883271327912124310] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_7_4_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.l suffix817 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.l ([3518677744236998518] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_7_4_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.r suffix818 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_4.r.r ([0, 543, 543, 543, 543, 543, 863, 863, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_7_4_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.l suffix831 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.l ([2712203755538149374] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_7_4_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.r suffix832 = some suffix833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_4.r.r ([2693820217399119870] ++ tail) = some tail from by
      intro tail
      rfl) suffix833
  | decide +kernel

theorem ok_root_7_4_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.l suffix833 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.l ([3153512074254807038] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_7_4_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.r suffix834 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_4.r.r ([3135146158366568430] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_7_4_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.l suffix835 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.l ([0, 1231, 863, 863, 1231, 1231, 1231, 1231, 1231, 1231, 863, 1231, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_7_4_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.r suffix849 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_4.r.r ([0, 863, 863, 863, 543, 863, 863, 863, 863, 1231, 863, 863, 863, 863, 863, 863, 863, 1231, 1667369677477535742, 543, 543, 5, 863, 543, 1231, 1231, 1231, 543, 1231, 1231, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_7_4_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.l suffix881 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.l ([0, 863, 863, 863, 863, 1231, 863, 1231, 1231, 863, 863, 1231, 1231, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_7_4_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.r suffix896 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_4.r.r ([0, 543, 543, 543, 543, 863, 543, 863, 543, 863, 543, 543, 543, 863, 863, 863, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 863, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_7_4_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_4.r suffix635 = some suffix929 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_7.l T4_4.l T5_4.r suffix636 = some suffix929
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_7_4_4_b25_b0
            · exact ok_root_7_4_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_7_4_4_b25_b2
            · exact ok_root_7_4_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
            · exact ok_root_7_4_4_b25_b4
            · exact ok_root_7_4_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_7_4_4_b25_b6
            · exact ok_root_7_4_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
            · exact ok_root_7_4_4_b25_b8
            · exact ok_root_7_4_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_7_4_4_b25_b10
            · exact ok_root_7_4_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix723)
            · exact ok_root_7_4_4_b25_b12
            · exact ok_root_7_4_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
            · exact ok_root_7_4_4_b25_b14
            · exact ok_root_7_4_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix831)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_7_4_4_b25_b16
            · exact ok_root_7_4_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_7_4_4_b25_b18
            · exact ok_root_7_4_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_7_4_4_b25_b20
            · exact ok_root_7_4_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_7_4_4_b25_b22
            · exact ok_root_7_4_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix832)
            · exact ok_root_7_4_4_b25_b24
            · exact ok_root_7_4_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
            · exact ok_root_7_4_4_b25_b26
            · exact ok_root_7_4_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
            · exact ok_root_7_4_4_b25_b28
            · exact ok_root_7_4_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_7_4_4_b25_b30
            · exact ok_root_7_4_4_b25_b31

theorem ok_root_7_4_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_4.l suffix929 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_4.l ([3996646950754234262] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_7_4_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_4.r suffix930 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_4.r ([0, 9, 4391956951859915878, 3833457769968095022, 3833167773776383694, 4500183010958282622, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 4130342896064093814, 863, 863, 863, 863, 863, 4608317583135046846, 9, 4610232605971076850, 9, 3396644615118728838, 4349730980887550554, 0, 543, 543, 543, 863, 543, 863, 863, 543, 9, 543, 863, 543, 863, 863, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 1231, 543, 4095110493355347190] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_7_4_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_4.l suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_4.l ([3546823929504996766] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_7_4_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_4.r suffix991 = some suffix1158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.r T4_4.l T5_4.r ([0, 3316886387084499778, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 0, 863, 863, 863, 863, 863, 2876962930304225670, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 0, 863, 863, 863, 863, 863, 863, 863, 863, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 5, 3961344414172845758, 0, 863, 863, 863, 863, 863, 863, 863, 863, 2506511945134250210, 0, 863, 863, 863, 863, 5, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 0, 863, 863, 863, 863, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 543, 863, 863, 863, 863, 863, 543, 863, 863, 863, 863, 5, 2652565045745192966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1158
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
