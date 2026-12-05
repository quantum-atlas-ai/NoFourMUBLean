import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_4.v).add v.v) T1_4 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 0, 2578908928844294522, 2651274386103962138, 0, 0, 0, 0, 0, 0, 0, 8440432882179278, 1877979061595945890, 3066489988158855738] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix15 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 2246660432498530906, 0, 0, 0, 13, 268659077187459698, 1182731472078178858, 7398149432834306, 1704841165345630898, 1272794668406123694, 79367155752245738, 7398303766055682, 2011534540390549554, 1705474483682609514, 0, 0, 844952703706601842, 9, 2037958004089260410, 889786390142973978, 0, 7328282704943386, 7284465473861674, 7267225193851154, 809407691820963458, 44046443827517482, 0, 7750803909203402, 458563438960964318, 1795922021536756622, 2210508128171061462, 2876351065701430834, 0, 0, 8907011679489534, 1228917775175523194, 5, 3881541877433897566] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix55 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 5, 0, 4427046125048689970, 4102830477229481990, 3589534889466141546, 0, 0, 1106135093412244122, 2109830880030952202, 1866926771096521862, 979664868375226986, 0, 187479934274047550, 260272868189925374, 7100244960590378, 21, 1096793642400075198, 890561053902131198, 6959241184443122, 7601698557013182, 2389863296986426026, 2138325822129868142, 845471672561519146, 8879722170379918, 13, 2417320300516109606, 1426145753246280274, 801196536924573262, 2280985257608227918, 1713346987021978322, 0, 1731493326452534574, 1408263612650467326, 6721295743556610, 7671749163425302, 13, 13, 1885266624507570778, 1435861036663639478, 13, 1930984316748778774, 2299606586670696626, 0, 13, 13, 2498534627449154330, 13, 0, 13, 0, 7855776758828750, 926629063679463422, 2363211134189931450, 0, 1569363740752632010, 0, 7415827057031594, 7204987221670018, 0, 21, 6924829671577890, 21, 7521967959136370, 7830234119363194, 21, 7530433314732258, 7983950730558266, 7258703400548314, 21, 7346398663284530, 7320242035423306, 6931535496018282, 0, 6801615599606130, 7329569379072746, 61537937665292642, 8185925527305246, 7214628370831346, 7619548475128266, 628788879817701786, 8501987385335142, 7733802901723674, 7443352684558442, 1444256909253269242, 0, 1381545163745163130, 1786697606226667482, 1283099289491106538, 260245922766648874, 8458377297992050, 8088359117255746, 7939400410937042, 2020515351077300098, 0, 2110772061309593626, 1724240946598218458, 674488912655152738, 8827366142761466, 13, 2093342601903819434, 1201238450569615010, 405284518291831346, 13, 13, 2075539309970868330, 13, 755738347057443838, 278735335498708578, 0, 8978076379720946, 7948791801126006, 7654733107034522, 179840526465465242, 1436283248810466154, 153118836399192330, 0, 0, 62528386785866786, 0, 8283319455511850, 864616368605549874, 432166827741335558, 1914000876767277430, 1616279653373179090, 909241503408640006, 2390875495177646150, 2723681316384167578, 2273027880221712390, 2174099523499406334, 0, 1, 2093161107803716910, 1183398792456575786, 0, 0, 4500098445880595334, 3816593545339343222, 0, 4508964113155244038] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix196 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1606090855548983642, 0, 3922643434611365786, 3580369853905889090, 3814803824124630498, 5, 3526327277313709314, 3526326495943997338, 0, 4075765392404292842, 3715477211895121874, 3868599860800111810, 3589376362082223914, 4382010554094666118, 4067523071200854022, 3904628606987187826, 4138815474095457150, 4075765839265800526, 3887379231984115718, 3724484557342598554, 3985693146802471654, 0, 3431750757932833122, 0, 3562354764615419794, 3652426602485835250, 0, 17, 0, 2073907635126398030, 0, 0, 538927855325674598, 2318069584859457802, 1499509599957415482, 0, 1228679127078608046, 2355026368102783730, 1832812177576646778, 0, 0, 7804533714192082, 2012922090695808082, 8952723587674686, 0, 1895345738606436358, 2129286362907238406, 0, 2588130260703191046, 2515299025123404578, 260170493573733486, 755439081504118994, 0, 4022418152369619830, 2803943016898002950, 2056029567247865762, 3442179478649970990, 2964753937105551902, 0, 4301640530831474694, 3545928266363813894, 3379233734848266246] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix258 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([197093402272078378, 0, 13, 3323664383746459378, 0, 3850585952185639142, 3607390898278319346, 3886613955000541782, 0, 0, 17, 17, 0, 2685310297604401778, 2577131650649975506, 13, 13, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix277 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([17, 17, 2666137922540107634, 2684152277445933242, 2999404638672163798, 3518171231545193262, 2549045778247936314] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix284 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 806152964500592694, 0, 2487211936168836502, 0, 1891887671059980286, 1603288392076091302, 2197764280604343806, 2035634767796460742, 2243274690157543158, 1963576962885811958, 2774223650347900614, 2495001083977473326, 0, 1783433163258383878, 0, 0, 1964731793893900286, 1649159372975042558, 1848192255104823294, 2387018949183496190, 2343087711481773846, 2018332057724137470, 2505876326438739814, 2208401712474304510, 2972987980521414654, 2666137147848048614, 2883426084780290046, 0, 1414770458341126142, 1729908675182653438, 1965216713772478462, 2413936299567804014, 2648958336101011454, 2431951033740179042, 2911456720725209198, 0, 0, 1993451812971093030, 2377907967395673906, 2828268256383390102, 3145687822128115718, 3443813285994541830, 2200949607038619110, 1, 7417102270483774, 2747230242580639750, 755434864167276110, 7759376779709558] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add v.v) T1_4 T2_4 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

noncomputable def run_root_7_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_1.v).add v.v) T1_4 T2_4 T3_7 T4_1 v

theorem ok_root_7_1_0 : run_root_7_1 T5_0 suffix334 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_7_1_1 : run_root_7_1 T5_1 suffix334 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_1 ([0, 1982983132872884222, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_7_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_1.l T5_2.l suffix339 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_1.l T5_2.l ([1139672424954707966] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_7_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_1.l T5_2.r suffix340 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_7_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_1.r T5_2.l suffix340 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.l T4_1.r T5_2.l ([0, 2153026458609598462, 2495695167138488318, 2171366029134909438, 2270831278493605886, 1784416680423792638, 2738493448196030462, 2639721308215681022] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_7_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_1.r T5_2.r suffix348 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.l T4_1.r T5_2.r ([0, 1774662929810829310, 1820041716056158206, 1432741373981102078, 1216990125820186622, 21, 2387107665495007230, 2072206960122642430] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_7_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_1.l T5_2.l suffix356 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_7_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_1.l T5_2.r suffix356 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_7_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_1.r T5_2.l suffix356 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.l T3_7.r T4_1.r T5_2.l ([330759784149999614] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_7_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_1.r T5_2.r suffix357 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.l T3_7.r T4_1.r T5_2.r ([6458061232356766] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_7_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_1.l T5_2.l suffix358 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_7_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_1.l T5_2.r suffix358 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_7_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_1.r T5_2.l suffix358 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.l T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_7_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_1.r T5_2.r suffix358 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.l T4_1.r T5_2.r ([1918539189791981462] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_1.l T5_2.l suffix359 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_1.l T5_2.r suffix359 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_1.r T5_2.l suffix359 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.l T2_4.r T3_7.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_1.r T5_2.r suffix359 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.l T2_4.r T3_7.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_1.l T5_2.l suffix359 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_1.l T5_2.l ([0, 2396010616330534646, 1900764384175136182] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_7_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_1.l T5_2.r suffix362 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_1.l T5_2.r ([0, 2026627842714832646, 1603289821708193534, 959275452549422726] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_7_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_1.r T5_2.l suffix366 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.l T4_1.r T5_2.l ([0, 2594396762126188542, 2261042798364041214, 2612736324086734846, 2279391165007515646, 5, 1756859327852191742, 2432846884716863486, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 195, 519, 519, 519, 195, 519, 519, 519, 519, 519, 519, 519, 2810252627595894638, 3215909969177731070, 2855508165359181822, 2765215901270654846, 5, 2846702378822737918, 2684724150533209774, 2423234266536148846, 2702966998353100526, 2432496294790401990, 2585811861160517102, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 2640083368560385718, 0, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 519, 519, 519, 519, 519, 195, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 519, 195, 519, 519, 519, 195, 2945360942490599174, 3279092743207902998, 3017567734968262622, 3026504359505558998, 3617081659968454150, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_7_1_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix492 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l ([1873680866453860350] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_7_1_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix493 = some suffix494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r ([1450342892658274302] ++ tail) = some tail from by
      intro tail
      rfl) suffix494
  | decide +kernel

theorem ok_root_7_1_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix494 = some suffix495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l ([1910061232374370302] ++ tail) = some tail from by
      intro tail
      rfl) suffix495
  | decide +kernel

theorem ok_root_7_1_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix495 = some suffix496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r ([1504755270749106174] ++ tail) = some tail from by
      intro tail
      rfl) suffix496
  | decide +kernel

theorem ok_root_7_1_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix496 = some suffix497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l ([1031824438719418366] ++ tail) = some tail from by
      intro tail
      rfl) suffix497
  | decide +kernel

theorem ok_root_7_1_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix497 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r ([248330702564110334] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_7_1_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix498 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 195, 519, 519, 519, 195, 195, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_7_1_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix529 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r ([0, 519, 519, 519, 519, 519, 21, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_7_1_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l ([2440957930882826014] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_7_1_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix544 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_7_1_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix545 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l ([2477109589627199486] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_7_1_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix546 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r ([2080749366224343038] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_7_1_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix547 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l ([2035633638153428822] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_7_1_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix548 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r ([1270022535105273718] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_7_1_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix549 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_7_1_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix571 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.l T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_7_1_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l suffix586 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.l ([2044721234145316862] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_1_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r suffix587 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.l T5_2.r.r ([1612376056841940990] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_7_1_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l suffix588 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.l ([2072111971564212222] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_1_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.l T4_1.r.r T5_2.r.r ([1657798789242908670] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_7_1_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l suffix590 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_7_1_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r suffix619 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.l T5_2.r.r ([383289750068924310] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_7_1_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l suffix620 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.l ([0, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 519, 519, 519, 195, 195, 519, 519, 195, 195, 195, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_7_1_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r suffix653 = some suffix685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.l.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.l T3_7.l.r T4_1.r.r T5_2.r.r ([0, 519, 519, 519, 519, 519, 195, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 195, 519, 519, 519, 195, 519, 519, 519, 519, 519, 519, 519, 195, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix685
  | decide +kernel

theorem ok_root_7_1_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l suffix685 = some suffix686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.l ([2576066211459718846] ++ tail) = some tail from by
      intro tail
      rfl) suffix686
  | decide +kernel

theorem ok_root_7_1_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r suffix686 = some suffix687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.l T5_2.r.r ([2206771446069087894] ++ tail) = some tail from by
      intro tail
      rfl) suffix687
  | decide +kernel

theorem ok_root_7_1_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l suffix687 = some suffix688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.l ([2630126758446358526] ++ tail) = some tail from by
      intro tail
      rfl) suffix688
  | decide +kernel

theorem ok_root_7_1_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r suffix688 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.l.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.l T4_1.r.r T5_2.r.r ([2206771317035470830] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_7_1_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l suffix689 = some suffix706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix706
  | decide +kernel

theorem ok_root_7_1_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r suffix706 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.l T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_7_1_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l suffix719 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.l ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_7_1_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r suffix752 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_4.l.r.v).add T3_7.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_4.r.r T2_4.l.r T3_7.l.r T4_1.r.r T5_2.r.r ([0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_7_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.l T4_1.r T5_2.r suffix491 = some suffix785 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_4.l T3_7.l T4_1.r T5_2.r suffix492 = some suffix785
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_7_1_2_b19_b0
            · exact ok_root_7_1_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix495)
            · exact ok_root_7_1_2_b19_b2
            · exact ok_root_7_1_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
            · exact ok_root_7_1_2_b19_b4
            · exact ok_root_7_1_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
            · exact ok_root_7_1_2_b19_b6
            · exact ok_root_7_1_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_7_1_2_b19_b8
            · exact ok_root_7_1_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix546)
            · exact ok_root_7_1_2_b19_b10
            · exact ok_root_7_1_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
            · exact ok_root_7_1_2_b19_b12
            · exact ok_root_7_1_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_7_1_2_b19_b14
            · exact ok_root_7_1_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_7_1_2_b19_b16
            · exact ok_root_7_1_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_7_1_2_b19_b18
            · exact ok_root_7_1_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_7_1_2_b19_b20
            · exact ok_root_7_1_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_7_1_2_b19_b22
            · exact ok_root_7_1_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
            · exact ok_root_7_1_2_b19_b24
            · exact ok_root_7_1_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
            · exact ok_root_7_1_2_b19_b26
            · exact ok_root_7_1_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
            · exact ok_root_7_1_2_b19_b28
            · exact ok_root_7_1_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_7_1_2_b19_b30
            · exact ok_root_7_1_2_b19_b31

theorem ok_root_7_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_1.l T5_2.l suffix785 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_1.l T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_7_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_1.l T5_2.r suffix786 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_1.l T5_2.r ([6477216719648546] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_7_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_1.r T5_2.l suffix787 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.l T3_7.r T4_1.r T5_2.l ([0, 402335203273473246, 2001304922506657302, 474620512048250846, 8484303578404114, 2559838997567969986, 5, 897969506800892090, 1556566908831004366, 0, 519, 519, 519, 195, 7752015029946026, 1183276880032167506, 7866063599806386, 519, 519, 519, 519, 5, 519, 519, 519, 195, 195, 1462549650765508942, 354317572029544082, 1462760142775775990, 195, 519, 519, 519, 195, 519, 1268534419203815030, 519, 818861176429498374, 1931424518215602182, 693287336753041414, 5, 5, 0, 519, 519, 519, 519, 519, 519, 519, 519, 2489598013034647558] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_7_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_1.r T5_2.r suffix840 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.l T3_7.r T4_1.r T5_2.r ([0, 6450390177286978, 0, 519, 519, 519, 195, 519, 519, 519, 519, 519, 21, 21, 0, 519, 519, 519, 519, 519, 519, 519, 519, 0, 519, 519, 519, 519, 0, 519, 519, 519, 519, 519, 21, 519, 519, 519, 519, 6811841999325410, 0, 519, 519, 195, 195, 519, 195, 519, 519, 195, 195, 519, 519, 519, 519, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195, 519, 519, 195, 195, 0, 519, 519, 519, 519, 195, 519, 519, 195, 519, 519, 195, 8249132433531270, 7597357322925758, 21, 0, 519, 519, 519, 519, 519, 0, 519, 519, 519, 519, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 0, 519, 519, 519, 519, 519, 519, 519, 519, 188858555290664966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_7_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_1.l T5_2.l suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_7_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_1.l T5_2.r suffix1007 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_1.l T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_7_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_1.r T5_2.l suffix1008 = some suffix1011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.l T4_1.r T5_2.l ([0, 3499302614451593014, 3734051796377664718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1011
  | decide +kernel

theorem ok_root_7_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_1.r T5_2.r suffix1011 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.l.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.l T4_1.r T5_2.r ([0, 2936353039574187822, 17, 3062452811418468222, 1175445313125374554, 17, 17, 3062454103741644494, 2675145085853576838, 3089475478495231078, 1463861338563409650, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 395, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 3706652078563654846, 3134511165904313590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_7_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_1.l T5_2.l suffix1071 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_7_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_1.l T5_2.r suffix1071 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.l.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_7_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_1.r T5_2.l suffix1071 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.l.v) T1_4.r T2_4.r T3_7.r T4_1.r T5_2.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_7_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_1.r T5_2.r suffix1073 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_1.r.v).add T5_2.r.v) T1_4.r T2_4.r T3_7.r T4_1.r T5_2.r ([0, 2784799076879317490, 1685362456840371154, 1721590914004022426, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 0, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 2660585205230891014, 1742001308424757254, 3207741806812854050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_7_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_1.v).add T5_2.v) T1_4 T2_4 T3_7 T4_1 T5_2 suffix338 = some suffix1110 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_4 T3_7 T4_1 T5_2 suffix339 = some suffix1110
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_7_1_2_b0
            · exact ok_root_7_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_7_1_2_b2
            · exact ok_root_7_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
            · exact ok_root_7_1_2_b4
            · exact ok_root_7_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_7_1_2_b6
            · exact ok_root_7_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_7_1_2_b8
            · exact ok_root_7_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_7_1_2_b10
            · exact ok_root_7_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_7_1_2_b12
            · exact ok_root_7_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_7_1_2_b14
            · exact ok_root_7_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_7_1_2_b16
            · exact ok_root_7_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
            · exact ok_root_7_1_2_b18
            · exact ok_root_7_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix786)
            · exact ok_root_7_1_2_b20
            · exact ok_root_7_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_7_1_2_b22
            · exact ok_root_7_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
            · exact ok_root_7_1_2_b24
            · exact ok_root_7_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
            · exact ok_root_7_1_2_b26
            · exact ok_root_7_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_7_1_2_b28
            · exact ok_root_7_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
            · exact ok_root_7_1_2_b30
            · exact ok_root_7_1_2_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_04
