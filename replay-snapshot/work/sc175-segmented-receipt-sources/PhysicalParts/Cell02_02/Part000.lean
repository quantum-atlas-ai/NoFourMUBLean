import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_2.v).add v.v) T1_2 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7680675665578090, 2714474312452647634, 62870081389934698, 8036148005378474, 3454221336345392866, 1399665114389690818, 620454417975049034, 3345328010858939570, 3264843039285189530, 4323407869359463394, 4566083090771479074, 5, 3646883481952197450, 4538603685433007390, 4186799547341794034, 5, 3871337326563040494, 4114557235995409654] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix18 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 1, 0, 1, 2994229651656436790, 0, 2867642590011402482, 2548998347847157286, 3164929188174513554, 3845192771672268998, 2678557745726048890, 0, 3466401635694258242, 3826460847335958362, 0, 3210975030042463486, 2985469663154020166, 9, 1832320614272642614, 2597695391420915030, 0, 4132388447250579406, 4447130050203438726, 9, 9, 4214784615981574938, 3953320451333750526, 4249770776717650950, 9, 3322765207621971158, 3434620630050515946, 4592762435476629754, 4565208507900501134, 4609461643549788578, 9, 3425631821844990922, 4258190616332085722, 0, 4195359191867099802, 4609040224375679018, 0, 1597931253347590142, 0, 3433952532135780350, 3699242379615420414, 2767499620850544638, 3172322029480873910, 1, 3263580040742313750, 3871204525931528030, 3199922612813840382, 0, 440523517794758654, 1, 2254580747136655358, 737282290510655486, 3308854169465331710, 1371656339545907198, 0, 1, 971939047815630846, 1007435879844032510, 1516183929895907326, 9, 1, 3690841068200427518, 2704298561259970494, 2299467929258471422, 3861556914897046606, 3411623056682057726, 2839028831993548798, 2083356601250791422, 0, 1, 1, 1, 1, 4274635711100309294, 3546691980014656582, 4599970617041624358, 0, 2559824380646129662, 2379451552298582014, 0, 4608226373256092674, 4607752773332623078, 4608024894794287298, 3342469746313576446, 4589175014167256582, 4607453759022541306, 4192858719975177398, 21, 2983215025407139262, 3716496612659347454, 0, 3482727244472831662, 1, 3924895877739924782, 4140910714852200446, 2974294356121743358, 21, 4608235262283885434, 4355259679237783550] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix121 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 1, 907715508619513854, 2711974663286333438, 2090662992396603390, 0, 2334027135982907390, 2514320911857963006, 1569163905402744830, 2181020006918868990, 1, 3044739426138017790, 3305648965422141102, 2675444710950244350, 3071462222051503774, 17, 0, 2693159158636908470, 2819260292153649706, 0, 9, 0, 9, 9, 9, 9, 0, 0, 710810627863342790, 0, 9, 9, 2280556990643998718, 0, 9, 1, 9, 7884220217577142, 9, 9, 682852444490239998, 9, 0, 1, 9, 377073390061711358, 809260452430606334, 9, 9, 9, 9, 9, 2947726434486501374, 1929628123475881766, 9, 9, 1133387925385760766, 0, 1, 1, 1, 1, 376800977214574590, 1, 1, 1, 1677285670480408574, 1, 655575991638192126, 1087587321150320638, 1, 1, 1174114041483242662, 9, 521215369665662646, 1263746169249910390, 0, 9, 1596151216852832254, 9, 0, 9, 9, 2406104429743140862, 3553805418463292926, 9, 9, 9, 3724485083282885998, 4183851876046506594, 2352720456605818878, 0, 2216935340852854782, 2954835259143651326, 1, 1, 1559779646723641342, 2234699620445695934, 1, 2063597702189649918, 3377707706768301742, 3715477395270028358, 3386715154020953318, 9, 9, 1416631586054409926, 2217550868300140054, 0, 2676407487529422790, 0, 2838941634264542414, 9, 0, 1, 1, 826923342134538150, 1, 2280319333552549886, 1, 1776286082928094862, 1, 3189922315834576878, 9, 1920787766521155062, 3734920345340488530, 3832755062046560254, 4120800479844691390, 2829503718509481302, 3936692553083702690] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix250 = some suffix260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 1227268865976471134, 2531030138610752482, 2630109210162068598, 2693159734129793690, 872588473807924114, 0, 1007278613850688758, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix260
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix260 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2386915173873359594] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix261 = some suffix263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([5, 2162632677352535402] ++ tail) = some tail from by
      intro tail
      rfl) suffix263
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix263 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([7407037645799366, 7152660455681686, 7276270150503830, 7903356842766278, 1, 1492048345174290430, 2327041600360808110, 0, 1, 0, 3571836049175965694, 3314656431241309718, 2937563319005618174, 2891582335337304062, 1, 0, 17, 2684153088949718374, 0, 0, 3905426991861157886, 3760512132465069846, 4328316381904326654, 3535331473121005414, 3379038608665538558, 3324138455375286270, 3843154972998971390, 3797446651034275814, 2784809036327530494, 2675865678960832510, 3216683661120770046, 0, 3269620383327972446, 3026426458183749078, 2756210760071146370, 3661433497864277806, 2513015560173055630, 3116505760808161278, 0, 0, 3128437565480167794, 2867159560810656558, 2489767269911646918, 2506344170276753414, 2110862808625418246, 2333391400273350662] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add v.v) T1_2 T2_2 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix309 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix309 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([322140691249917950, 6845536252063622] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix311 = some suffix316 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([764222160434855246, 1164769917122498558, 1272611241915953150, 2056000941777231518, 2694641833966837142] ++ tail) = some tail from by
      intro tail
      rfl) suffix316
  | decide +kernel

noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_3.v).add v.v) T1_2 T2_2 T3_7 T4_3 v

theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix316 = some suffix316 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix316
  | decide +kernel

theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix316 = some suffix316 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix316
  | decide +kernel

theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix316 = some suffix317 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_2 ([2290669755471024062] ++ tail) = some tail from by
      intro tail
      rfl) suffix317
  | decide +kernel

theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix317 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_3 ([0, 3280398518376325118, 2722401272115503102, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix321 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_4 ([0, 3081471851206074366, 3107491226883506118, 0, 3207114813408497662, 3180435971516026878, 1, 2946152643436154878, 5, 2874459881468866558, 1, 2757427571985584126, 0, 2909447045646864382, 3188696112405745662, 17, 2819682865075253246, 3179987748670410750, 3152526749957033870, 3071989035327606782, 3062454474159919094, 2648563946055979006, 2657166744024895486, 2927777888538775550, 2927364764174340094, 2504800619215888382, 2486329128745025534, 2856063213631541246, 0, 2468288178173857790, 343, 343, 343, 2333329860561481726, 343, 2639495045012123646, 343, 343, 343, 343, 343, 2270297126541324286, 343, 2504413641904394238, 343, 2072323675864932350, 343, 2351467309791768574, 343, 2252273871876403198, 343, 343, 343, 2054317979026337790, 343, 343, 343, 2828742445525184510, 2819322121914396670, 2721034089251663870, 2301345542708514206, 3388441135578881990, 0, 3324577496842461182, 3850865104904825058, 3134845916592394238, 2261756241615265574, 2838677521753522174, 0, 4305803390924888838, 343, 2316498215697915230, 2244124413299531014, 3607828852837354350, 343, 5, 1748179384814387198, 3608379162101816138, 343, 5, 3567789780395628754, 3247800607909616762, 343, 1695529443356843046, 343, 2425762614140213186, 2631590665829908478, 0, 2725510469929925718, 343, 3135755625209593854, 1882668694809112070, 3109270207177621502, 0, 2784986015117484030, 0, 2279647270679715838, 2279278040864305150, 2567833301009289214, 2558439335596019710, 5, 2009449289302278142, 2388098334675558398, 0, 2027287705201815550, 2063193382663196670, 2252397034195038206, 343, 1748311111251927038, 1784181621495955454, 2009431602107465726, 343, 2000266038793621502, 343, 2225384172473987070, 343, 1730296618311933950, 343, 1982418688851042302, 343, 1739277480584151038, 1784181561190481918, 1964378047831494654, 1982260547866038270, 5, 1424201806778900438, 1613387900488572926, 1631244046582841342, 1712255831347437566, 1748161500210503678, 1919350787596775422, 1946240486890246142, 1379148166829891582, 1577367796558962686, 343, 2423770675003273214, 2405378302150103038, 2226038816438476798, 1473026825776496638, 2108857913132859390, 2081497906246897662, 1803114645150597118, 1703675191433068542, 1, 1865404083097128958, 1596010347431731198, 1460577242437779454, 2659456817456750006, 0, 5, 2037433578886798630, 5, 1974655102895529662, 1776189319984193150, 1687436295472683242, 1569639880164645842, 5, 1272410946400165046, 2352789486699995134, 991673515408113662, 2371225891826048934, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_7_3_5 : run_root_7_3 T5_5 suffix483 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_5 ([0, 0, 17, 17, 17, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 17, 2639116779243802446, 17, 0, 3400237441151805158, 0, 343, 343, 2171649580410608774, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 2522024293468187258, 2236638488713761678, 2056327760087732230, 0, 343, 2864297401905022386, 0, 2558052547983675350, 17, 1954905051412152318, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 1820087230053552126, 2009159043252539390, 343, 1469097065514074038, 1514009916452061078, 343, 343, 343, 343, 343, 343, 2251808237644295766, 2395949143783231486, 2071997971734564862, 2008613600311561990, 2054080733337882622, 2017621219755913214, 1568088270741872638, 1567903578617462342, 1819990095291518974, 1298030227947593726, 1103900875854544830, 0, 17, 0, 1829784932591869046, 1712405795742276106, 1669519341432870194, 1291402322651508950, 1451411877581037126, 1162676370468699254, 1327271891911579298, 1308238077465991994, 1069319037009541586, 1336384991797450322, 926799791181009790, 925449529728179286, 447804696539831146, 0, 1667378595620980578, 1042191886171617202, 490978722583301454, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_7_3_6 : run_root_7_3 T5_6 suffix586 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_3_7 : run_root_7_3 T5_7 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_3_8 : run_root_7_3 T5_8 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_3_9 : run_root_7_3 T5_9 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_3_10 : run_root_7_3 T5_10 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_3_11 : run_root_7_3 T5_11 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix316 = some suffix587 := by
  have h12 : allH [] run_root_7_3 suffix587 = some suffix587 := rfl
  have h11 := prepend (f := run_root_7_3) ok_root_7_3_11 h12
  have h10 := prepend (f := run_root_7_3) ok_root_7_3_10 h11
  have h9 := prepend (f := run_root_7_3) ok_root_7_3_9 h10
  have h8 := prepend (f := run_root_7_3) ok_root_7_3_8 h9
  have h7 := prepend (f := run_root_7_3) ok_root_7_3_7 h8
  have h6 := prepend (f := run_root_7_3) ok_root_7_3_6 h7
  have h5 := prepend (f := run_root_7_3) ok_root_7_3_5 h6
  have h4 := prepend (f := run_root_7_3) ok_root_7_3_4 h5
  have h3 := prepend (f := run_root_7_3) ok_root_7_3_3 h4
  have h2 := prepend (f := run_root_7_3) ok_root_7_3_2 h3
  have h1 := prepend (f := run_root_7_3) ok_root_7_3_1 h2
  have h0 := prepend (f := run_root_7_3) ok_root_7_3_0 h1
  exact h0

noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_4.v).add v.v) T1_2 T2_2 T3_7 T4_4 v

theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix587 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_3 ([0, 3627359355102670846, 3154781191300771838] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_7_4_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_4.l suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_4.l ([4086642833972715206] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_7_4_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_4.r suffix592 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_4.r ([0, 3580578944126316542, 3440756644674653982, 4085086731855794174, 3967676950397202254, 3752005391448428542, 3733490113827917670, 4166748852494102174, 4607292400966303502, 3490559436377075710, 17, 3590007415873122302, 3625420911507001342, 13, 4067326613366292030, 3315113243212517374, 3314664977417252862, 3779035999421075454, 3814607743116537854, 4608163619468328758, 0, 3026601821421694974, 343, 863, 343, 863, 343, 863, 343, 343, 343, 3413840341917962238, 343, 343, 343, 3751644871336529918, 343, 863, 343, 863, 343, 863, 343, 863, 343, 343, 343, 3179794225233858558, 343, 343, 343, 863, 343, 4139666025411530750, 0, 863, 863, 4571158359180140398, 863, 863, 863, 863, 863, 3967676756729798646, 3814554640099483510, 4553143814759210886, 4354985783467917062, 4490339521937497814, 343, 4157899982801296258, 4283789666034629538, 863, 863, 863, 863, 863, 863, 863, 863, 3688585937881624574, 343, 4327973076101300222, 4165834977016512374, 863, 343, 863, 863, 3198080925202141182, 3179627074178674686, 3671028408489906174, 3670580155571163134, 3216490624297234430, 0, 343, 343, 3377829051303120894, 343, 343, 343, 3652627166445531134, 343, 3571623855752278014, 343, 343, 343, 3143782926029090814, 343, 343, 343, 343, 343, 2738547384637214718, 343, 3116770021387735038, 343, 343, 343, 3243028676948209662, 343, 3851646412360552366, 4049162835667529726] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_7_4_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_4.l suffix713 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_4.l ([3726350465481469470] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_7_4_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_4.r suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_4.r ([4608523953117522250] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_7_4_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_4.l suffix715 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_4.l ([3645496779267501718] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_7_4_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_4.r suffix716 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_4.r ([0, 4032093863284715054, 4607825439112931254, 3609450389728471610, 3807441647657928866, 3628599485759611718, 3353827131349672854, 3572937807777197518, 3869511278253051302, 13, 3492260042628663650, 3915220536200691710, 0, 863, 343, 863, 863, 4015328511132977154, 863, 863, 863, 4499373727439842162, 343, 4139824011921177766, 343, 3591937369560262954, 343, 4608436299635644622, 4607943942087907226, 863, 343, 863, 343, 863, 863, 863, 863, 4044919466776075422, 343, 863, 343, 2443987259989432754, 343, 863, 343, 3699592751002970874, 0, 863, 863, 863, 863, 863, 863, 863, 3834357691870091514, 863, 13, 863, 3416552070204867810, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 343, 863, 863, 863, 863, 863, 863, 3372338509804820306, 3300589174772232702, 3272788726276761138, 3336151382760907414, 3460497350858092526, 0, 3630420973520305026, 343, 3932746390160030934, 343, 343, 3308439291011171866, 343, 343, 343, 343, 4081013336874568922, 343, 2335953181827144410, 343, 3910523308747532942, 343, 2761600255484931182, 343, 3743392895745994662, 343, 3038469604317046434, 343, 3352877152547941138, 0, 3717290489921337658, 343, 13, 13, 13, 3353554452072117354, 13, 343, 3753231325968013826, 343, 13, 3753451228411238394, 3299572829278463258, 343, 13, 863, 3618167317712607802, 343, 13, 13, 13, 343, 13, 13, 2966658301297797354, 2921987343530493226, 13, 3047705502175003850] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_7_4_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_4.l suffix851 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_7_4_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_4.r suffix851 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_4.r ([0, 13, 3672676706414372850, 3308791134966981590, 13, 3398001109760788634, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_7_4_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_4.l suffix858 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_4.l ([3397376587205300062] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_7_4_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_4.r suffix859 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_4.r ([0, 3108070213533347838, 3080609171845074942, 3563029609335820286, 3544566979390803966, 3099493460581634046, 3062972464555356158, 13, 3662196161175613270] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_7_4_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_4.l suffix868 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_7_4_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_4.r suffix868 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_4.r ([3316364570354232430] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_7_4_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_4.l suffix869 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_4.l ([3154727565388180862] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_7_4_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_4.r suffix870 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_4.r ([0, 3109339725360008990, 3162855155516960654, 13, 3172636410656565882, 2885391197501990514] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_7_4_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_4.l suffix876 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_7_4_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_4.r suffix876 = some suffix877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_4.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix877
  | decide +kernel

theorem ok_root_7_4_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_4.l suffix877 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_4.l ([0, 2964448327654551550, 3405809251248082942, 2919829819813449726, 3509791599592615934, 1, 3261768469554802686, 2739764647687385086, 3325257934981525502, 2523390697161396222, 2964707734720385022, 2352728746232578046, 2929118321898311678, 1, 1, 2118611608254889982, 2686029091816607742] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_7_4_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.l suffix895 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.l ([2946108774309097470] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_7_4_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.r suffix896 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.r ([2927698869382615038] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_7_4_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.l suffix897 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.l ([3396485693241995262] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_7_4_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.r suffix898 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.r ([3405079802466848766] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_7_4_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.l suffix899 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.l ([3393212934003036158] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_4_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.r suffix900 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.r ([0, 863, 343, 863, 863, 863, 343, 863, 343, 2513526213853319166, 343, 2882732941113454590, 343, 3288324117454921662, 343, 863, 343, 1231, 863, 863, 863, 863, 863, 863, 863, 1231, 343, 1231, 1115, 1231, 343, 863, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_7_4_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.l suffix933 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.l ([0, 1231, 863, 3986139729928257534, 863, 1231, 863, 1231, 863, 3441319087260176382, 1231, 3968151565221642238, 3949996583834247166, 1231, 1231, 4301795268022886062, 4436665762215100150, 1231, 863, 1231, 1231, 1231, 863, 1231, 863, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_7_4_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.r suffix966 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 3359999542277312510, 863, 3922825611394064382, 863, 863, 343, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 1115, 863, 1231, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_7_4_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.l suffix999 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.l ([2784049281904627710] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_7_4_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.r suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.r ([2756649761327902718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_7_4_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.l suffix1001 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.l ([3243442118938800126] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_7_4_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.r suffix1002 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.r ([3225032222602244094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_7_4_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.l suffix1003 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.l ([0, 1, 2495652363962650622, 2919016421220569086, 2882873438201073662, 2378945604456157182, 2342776250320695294, 2955299944403038206, 2892100247958302718, 1, 1, 1, 2855860524969783294, 2369947063947800574, 2324779315248943102, 2928304580420726782, 2856106480814264318, 1, 2162579849260494846, 1231, 1231, 1919820850569101310, 1883669067144855550, 1231, 1231, 1, 1, 1, 1115, 1, 1865663340258275326, 2415119159061434366, 2352735770152538110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_7_4_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.r suffix1036 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.r ([0, 2477506135710240766, 343, 1115, 343, 343, 343, 1115, 343, 2468507638147338238, 343, 1115, 343, 2247899747032219646, 343, 1115, 343, 2162465594523750398, 343, 1115, 343, 1865518466598973438, 343, 1115, 343, 1115, 343, 1115, 343, 1847521531518832638, 343, 1115, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_7_4_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.l suffix1069 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.l ([3334779190981758970] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_7_4_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.r suffix1070 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.r ([0, 1115, 343, 1115, 1115, 1115, 343, 1115, 1115, 1115, 343, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 343, 1115, 863, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_7_4_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.l suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.l ([2478086703484858366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_7_4_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.r suffix1104 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.r ([2450722341502029822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_7_4_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.l suffix1105 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.l ([2928410957470052350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_7_4_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.r suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.r ([2901037833745526782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_7_4_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.l suffix1107 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.l ([2389737874099543982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_7_4_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.r suffix1108 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.r ([0, 1231, 1231, 1231, 863, 1231, 863, 863, 863, 1231, 1856318045032787966, 1231, 1231, 1231, 1231, 1231, 863, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 863, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_7_4_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.l suffix1141 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.l ([0, 1231, 1231, 1231, 1231, 1231, 863, 1231, 863, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 995, 1231, 1231, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_7_4_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.r suffix1173 = some suffix1206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 543, 863, 863, 863, 863, 1231, 1115, 995, 995, 863, 863, 863, 863, 1231, 543, 543, 543, 863, 543, 863, 543, 1231, 1231, 995, 543, 1231, 863, 1231, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1206
  | decide +kernel

theorem ok_root_7_4_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.l suffix1206 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.l ([2270995638639783934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_7_4_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.r suffix1207 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.r ([2216622873049034750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_7_4_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.l suffix1208 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.l ([2721328628651372542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_7_4_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.r suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.r ([2666955888822013950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_7_4_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.l suffix1210 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.l ([1830886432563589118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_7_4_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.r suffix1211 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.r ([0, 1793399462909095934, 1811299580903665662, 1115, 1115, 1231, 1361269824210763774, 1115, 1115, 1, 1115, 1115, 1115, 1334406332916817918, 1115, 1115, 1115, 1231, 1415238226935734270, 1231, 1115, 1231, 906784829071490966, 1231, 1115, 1, 1361212563556065278, 1115, 1115, 789796714675625982, 789673646649262062, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_7_4_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.l suffix1244 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.l ([0, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1, 1115, 1, 1115, 1231, 1115, 3198709111133204478, 1115, 1231, 1231, 1231, 995, 1231, 1231, 1231, 1231, 1231, 1231, 1, 1231, 1231, 1231, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_7_4_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.r suffix1277 = some suffix1310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.r ([0, 1115, 1115, 995, 995, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 995, 1115, 1115, 1115, 1115, 1115, 1115, 995, 995, 1115, 1115, 995, 995, 1115, 1115, 995, 995, 1115, 1115, 1115, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix1310
  | decide +kernel

theorem ok_root_7_4_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_4.r suffix894 = some suffix1310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.l T4_4.l T5_4.r suffix895 = some suffix1310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_7_4_4_b17_b0
            · exact ok_root_7_4_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
            · exact ok_root_7_4_4_b17_b2
            · exact ok_root_7_4_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_7_4_4_b17_b4
            · exact ok_root_7_4_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_7_4_4_b17_b6
            · exact ok_root_7_4_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_7_4_4_b17_b8
            · exact ok_root_7_4_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
            · exact ok_root_7_4_4_b17_b10
            · exact ok_root_7_4_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
            · exact ok_root_7_4_4_b17_b12
            · exact ok_root_7_4_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_7_4_4_b17_b14
            · exact ok_root_7_4_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_7_4_4_b17_b16
            · exact ok_root_7_4_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_7_4_4_b17_b18
            · exact ok_root_7_4_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
            · exact ok_root_7_4_4_b17_b20
            · exact ok_root_7_4_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
            · exact ok_root_7_4_4_b17_b22
            · exact ok_root_7_4_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_7_4_4_b17_b24
            · exact ok_root_7_4_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
            · exact ok_root_7_4_4_b17_b26
            · exact ok_root_7_4_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_7_4_4_b17_b28
            · exact ok_root_7_4_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_7_4_4_b17_b30
            · exact ok_root_7_4_4_b17_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
