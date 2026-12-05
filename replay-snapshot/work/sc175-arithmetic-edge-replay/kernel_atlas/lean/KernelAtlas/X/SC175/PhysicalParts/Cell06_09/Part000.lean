import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_9.v).add v.v) T1_6 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2612094889557478002, 2729188951364172018, 2341878062401084034, 2404928895086401882, 5, 2289148032084908690, 1873502263402519074, 2026625719580063858, 2127607784247744490, 0, 0, 0, 6881751625935666, 6855406665403050, 1391864225511956478, 973808875608210454, 7048619779443282, 7083856080702074, 268239437983636426] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2702166856402160146, 2837275324998088946, 2406183307449463758, 17, 2612094701132699778, 2756210241295660402, 0, 2567058301761099842, 2720180912253900618, 2801244779297772470, 3161533676906590398, 2847904023798636550, 2947019301286494214, 0, 0, 0, 4756233629915738, 1396122347428321930, 0, 1702367337172421450, 17, 0, 0, 21, 21, 5459602908486290, 6458267970189434, 0, 13516678323149902, 5965635112630658, 17, 482788660601682618, 6221871653509386, 0, 364948065539131818, 1179950021058562650, 4994999074133786, 2801246715319019890, 0, 1774425137066953410, 1094382280206596322, 17, 1909533606098561546, 17, 3260614572453767106, 0, 4774340549188466, 1396123068676221618, 1815313123592383682, 0, 0, 1810454010158996290, 1523139228739681226, 2476987038569294346, 2567060193019288178, 0, 7241954112088490] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix76 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([17, 0, 3062454854110380838, 3463275315200778798, 3959941236815786654, 3027556707089080326, 3217350040173379590, 3000974776335638534, 3352598483211960326, 0, 0, 3062455613265684650, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix89 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3450956782327447558, 3680657801250832390, 3924309706462261254] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix92 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 2139218610140263890, 3544341108183811594] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix95 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3571477647259558630, 3234587284424581950, 17, 0, 3278628609247692770, 3053448782304872826] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix101 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3396804830317872362, 3072972207495145186, 3262211216724598790, 3100635938366554118, 2479435609534372506, 2759554291399310342, 0, 2209279507823618618, 0, 0, 3491253218404831718, 3563632809965826054, 3134853731216478894, 3472940950751563782, 3307023465280983374, 3370338794559365126, 2829101546354446846, 3162698480526389254, 3823631829680091550, 3144133136908284978, 3608013313095577870, 0, 3442476137033957382, 3451158001160609798, 1, 3244256378401513478, 3869372341652742150, 3753004969488859142, 3644627912900608006, 3609100973653680134, 0, 0, 2378749975983584426, 0, 3053446925122982270, 2170969736059958078, 2702518066813120518, 1927547585149080326, 3179547491040334930, 2639115098088912178, 3089475473134301878, 2476986455884404042, 0, 3378498106838536198, 3036642426861043718, 3751505038794658078, 3932502647955496966, 17, 3562705818601086982, 3644610990238597126, 2927346744980173574, 3616617776588644358, 0, 1283532116687211082, 0, 0, 3233592861340117074, 2945362854270102042] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add v.v) T1_6 T2_9 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix159 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix161 = some suffix184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 0, 2838459632797221590, 2865885850383467086, 2955913589059444742, 2866219647779667974, 2360853772033033354, 2541415570863043526, 2667410808985878662, 2730918359585103878, 2127761703728768338, 2362177584024199398, 3071894746615801674, 3215710869209875754, 3216203449765291014, 2955737940738745682, 0, 2731085517879997358, 2794425832950284294, 9, 2596707699956514822, 3324813207556342542, 3064290523845559418] ++ tail) = some tail from by
      intro tail
      rfl) suffix184
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix184 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([3716837132585668758, 0, 2830102624573677574, 2767315906070749190, 2623561546661265414, 3423421810808627646, 3396778401592025094, 3217307360268796358, 0, 2740540422566043654, 2650741267564371974, 3253705549499277318] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix196 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([3663839740202848278] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix197 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([3128305799311398970] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix198 = some suffix200 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([9, 3200388128921762346] ++ tail) = some tail from by
      intro tail
      rfl) suffix200
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix200 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([0, 0, 2425170815455349162, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

noncomputable def run_root_7_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_7.v).add v.v) T1_6 T2_9 T3_7 T4_7 v

theorem ok_root_7_7_0 : run_root_7_7 T5_0 suffix204 = some suffix317 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_0 ([0, 13, 3933111430784806926, 3000325451311150130, 0, 3144099451479441454, 3207325278496968830, 3698270242639298846, 3189002965191885478, 3378207158027747646, 3554093116840395254, 3208726780805567874, 3055296531221431346, 3618211609768415238, 2604417839866983374, 0, 3279558760035246366, 1, 2855948076956221782, 3063219436219400198, 3315820125238329878, 3572569537866539102, 2766095522877985334, 3072384535702278214, 3225691512137007302, 1, 2766060836721991918, 2955370591112970246, 3225906522494812614, 3491663160147542030, 2631181116822802918, 2937478951493099526, 3500208414194795054, 3662382251828093126, 3126110951622664774, 3324322352303186142, 13, 3860817020872827326, 3135390206990902102, 3432654411194515870, 3459851969473602006, 3635536618873905254, 3054246905990922726, 3270463926267748470, 3536698387622036222, 3797942642439250278, 3018490208035103494, 2997959378414981126, 3253973883751761074, 2388966096183056026, 0, 2676378771370922910, 3252945076790825078, 3762291604974092534, 2442411682051691350, 2003350393047740894, 2480172783232948202, 13, 13, 3519008962939593826, 3852609587025052678, 2947016626185069906, 0, 4041110625447862838, 2196279156042363890, 2534278002301203062, 3851977007514591918, 4005134682296410630, 1913176657611453050, 507, 3406682855137822010, 2116471928809034294, 13, 871, 871, 13, 871, 871, 871, 871, 13, 3934140572504934146, 2894380803639667074, 3671458449372435498, 13, 3510309626973889626, 2883763921145030226, 0, 3905576249453814294, 3414323366220964710, 3599006384423248406, 4185163562267992934, 3527255584194356402, 3833526961882858302, 3734597535590089494, 3896758217738518982, 3369489714446418702, 3563179949083287998, 13, 4158335590219227926, 3450892379931354210, 3614450969781814290, 3887253944738857854, 4121937159590741314, 3698287255004439642, 3887473907193783094, 13, 4185154680258577618, 0, 3564326433736484602, 13, 3555459972087391898, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix317
  | decide +kernel

theorem ok_root_7_7_1 : run_root_7_7 T5_1 suffix317 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_1 ([0, 3681368660509491206, 0, 3806506467790954502, 3536018111912951814, 1, 3887544537738715142, 3879061203546849286, 3708698945227710470, 4610261091484373174, 4421661538384773422, 3483377557383503878, 0, 1, 1, 3207857939837345798, 1, 1, 1, 1, 3441627314933850118, 1, 4113133309899702278, 3689544681368764422, 3707977331812777990, 1, 3351775293347479558, 1, 3987226176054870022, 0, 1255, 507, 1255, 507, 507, 507, 1, 507, 507, 871, 1255, 507, 507, 1255, 1255, 507, 1255, 871, 507, 507, 871, 1255, 507, 507, 3582017391420547078, 4200229647367049222, 4150612610836635654, 0, 3546339673229029382, 2607084019606310918, 1, 3093969031429670874, 4483219087755035246, 4384104711304601990, 4610006976119054542, 3462612809524013658, 4591411032204829014, 0, 1255, 1255, 4168406917881914546, 507, 507, 4240508492586165246, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 507, 507, 2868665425342186022, 1255, 4429863253436391430, 3390792710072969802, 3354914669920512490, 4151384203577638918, 0, 3869125785430859990, 3941473959507574790, 4454900565157708134, 4608450129390059574, 4167872292592394246, 3871266098467661402, 4610776782581908490, 0, 4085773316049338510, 3815241014065987718, 3833545992580694022, 4536506206501577094, 4256918378291577126, 4410371146955030534, 4085953704675614782, 3788421795160612910, 3752687993314533382, 4482665475731251518, 0, 871, 1255, 871, 871, 871, 1255, 871, 871, 871, 1255, 507, 507, 871, 1255, 507, 507, 871, 1255, 871, 871, 871, 1255, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 4248452855580565510, 4094463795825680918, 21, 4608334870125495182, 4608669774025360054, 4094683775460450758, 4355963240419524638, 4608563697443136302, 4608845841998291534, 0, 4338771447357857798, 4185745971761414150, 4609154241688560054, 0, 4096050256630957554, 4609997570257560762, 3462216985962564330, 3854945152046574570, 4258346969356494170, 0, 1255, 1255, 871, 1255, 1255, 1255, 871, 1255, 871, 871, 871, 1255, 871, 871, 871, 1255, 871, 871, 871, 871, 871, 4610094507937539078, 3462392907864722194, 3846070005990181874, 3943042218349897754, 4555962775793780610, 4033254948502841306, 4610129254239282978, 13, 3908750647743237254, 0, 4610534942766064770, 4610526336037151662, 4610481844655052450] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_7_7_2 : run_root_7_7 T5_2 suffix512 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_7_7_3 : run_root_7_7 T5_3 suffix513 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_3 ([3502070548813539010] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_4 : run_root_7_7 T5_4 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_5 : run_root_7_7 T5_5 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_6 : run_root_7_7 T5_6 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_7 : run_root_7_7 T5_7 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_8 : run_root_7_7 T5_8 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_9 : run_root_7_7 T5_9 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_10 : run_root_7_7 T5_10 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_7_7_11 : run_root_7_7 T5_11 suffix514 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_7 T5_11 ([0, 2154084093610276354] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix204 = some suffix516 := by
  have h12 : allH [] run_root_7_7 suffix516 = some suffix516 := rfl
  have h11 := prepend (f := run_root_7_7) ok_root_7_7_11 h12
  have h10 := prepend (f := run_root_7_7) ok_root_7_7_10 h11
  have h9 := prepend (f := run_root_7_7) ok_root_7_7_9 h10
  have h8 := prepend (f := run_root_7_7) ok_root_7_7_8 h9
  have h7 := prepend (f := run_root_7_7) ok_root_7_7_7 h8
  have h6 := prepend (f := run_root_7_7) ok_root_7_7_6 h7
  have h5 := prepend (f := run_root_7_7) ok_root_7_7_5 h6
  have h4 := prepend (f := run_root_7_7) ok_root_7_7_4 h5
  have h3 := prepend (f := run_root_7_7) ok_root_7_7_3 h4
  have h2 := prepend (f := run_root_7_7) ok_root_7_7_2 h3
  have h1 := prepend (f := run_root_7_7) ok_root_7_7_1 h2
  have h0 := prepend (f := run_root_7_7) ok_root_7_7_0 h1
  exact h0

noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_8.v).add v.v) T1_6 T2_9 T3_7 T4_8 v

theorem ok_root_7_8_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_0.l suffix517 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_0.l ([2306138640402199834] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_7_8_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_0.r suffix518 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_0.r ([0, 2936502963141693806, 2873548775626297830] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_8_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_0.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_8_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_0.r suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_8_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_0.l suffix521 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_7_8_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_0.r suffix521 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_7_8_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_0.l suffix522 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_7_8_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_0.r suffix522 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_7_8_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_0.l suffix522 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_0.l ([0, 1928066099697767046, 1531977721670259614, 2477232214575846302, 2324312171744514886, 1711497656606905214, 2036345231707001954, 1157774547068114066] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_7_8_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_0.r suffix530 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_0.r ([0, 2297194289403531678, 2522427270668439566, 5, 2180241462350393390, 2144265467659047222, 2396607998919323654, 1369321391706001814, 1594554390117224454, 1712104355097211422, 1982364648170049542, 5, 725658857702945118, 2648395569083560574, 2846598156491215118, 2080669800932446958, 2242799610872861054, 2441440602830984054, 0, 871, 507, 507, 871, 1255, 871, 871, 1255, 1255, 871, 871, 871, 871, 871, 871, 871, 871, 1513233599627588526, 1603288377837154814, 2513489941941555734, 2747721334958076062, 1864620241505964630, 2062805253907460318, 2243502216041493278, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 871, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 1189220837320659798, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 871, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_7_8_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_0.l suffix627 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_7_8_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_0.r suffix627 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_0.r ([0, 1378108997679919574, 491322211907400606] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_7_8_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_0.l suffix630 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_0.l ([969839701743630050] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_7_8_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_0.r suffix631 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_0.r ([0, 5, 852413272639403114, 1565574100150121566, 5, 8300608666713142, 2009454377009411522, 2298120545549415594, 5, 1742035441537203526, 1604425303034115426, 0, 1894103136868496678, 507, 507, 1096838751360907258, 507, 507, 507, 507, 862150087051048770, 853785203544422298, 5, 507, 871, 871, 871, 507, 2677398781748373690, 2858044143516158274, 5, 1943655969372239510, 871, 507, 507, 507, 871, 871, 871, 507, 366007358154864370, 0, 507, 507, 507, 507, 5, 507, 5, 507, 1245808253484890978, 1107458902501924374, 7940621662133582] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_7_8_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_0.l suffix684 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_7_8_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_0.r suffix684 = some suffix686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_0.r ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix686
  | decide +kernel

theorem ok_root_7_8_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_0.l suffix686 = some suffix686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix686
  | decide +kernel

theorem ok_root_7_8_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_0.r suffix686 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_0.r ([0, 3269716181051662998, 3423013652724298662, 3589453758681760742] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_7_8_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_0.l suffix690 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_7_8_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_0.r suffix690 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.l T4_8.r T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_7_8_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_0.l suffix691 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_7_8_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_0.r suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.r T4_8.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_7_8_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_0.l suffix692 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_7_8_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_0.r suffix692 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.l T3_7.r T4_8.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_7_8_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_0.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_0.l ([2360454016597956194] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_7_8_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_0.r suffix693 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.l T4_8.l T5_0.r ([0, 3008639198030644094, 3197825790090510902, 2513015012913714158, 2675144797084291774, 2963875189151012018, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 2215794540201612490, 0, 5, 871, 871, 5, 871, 871, 1315, 2720277361519985406, 871, 871, 871, 871, 871, 871, 871, 871, 2918769558572360478, 3125970566321553870, 2368961449162904390, 2567137648291484158, 2018976035340154982, 0, 871, 507, 871, 507, 871, 871, 871, 507, 507, 507, 507, 507, 871, 507, 507, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 507, 871, 871, 871, 507, 1972837766504346738, 0, 871, 507, 871, 871, 871, 507, 871, 871, 507, 507, 871, 507, 507, 507, 871, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 507, 871, 871, 871, 507, 871, 507, 3350903587070477474, 3535577774819992454, 17, 3062454004227056622, 3459340924200134170, 3788095046933914874, 2864347482504148490, 0, 1315, 871, 871, 871, 871, 871, 871, 871, 871, 1315, 871, 871, 3306087527481959498, 3499768940255986478, 2846307438744724562, 3035485217531675454, 3369506512063530450, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 2693457081757898170, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_7_8_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_0.l suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_0.l ([1666337784710313802] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_7_8_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_0.r suffix910 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.l T4_8.r T5_0.r ([0, 17, 1567259597586764938, 1864497138909942790, 1981590935371608814, 1148424677958153434, 1161935828868289478, 590031916288177322, 17, 2323863733722690994, 17, 2495000914892416006, 1963575634986128866, 0, 17, 871, 17, 871, 871, 1139418444693427014, 871, 871, 17, 1765418608473952886, 871, 871, 1058353595658482534, 968281779137704694, 17, 1315, 2467979136932455490, 871, 135, 871, 871, 17, 135, 871, 871, 1774425386805130230, 135, 1495202072175859090] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_7_8_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_0.l suffix952 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_0.l ([2118336702202460274] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_7_8_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_0.r suffix953 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_0.r ([0, 2784614360321923010, 0, 871, 871, 871, 871, 13, 2020911173153652134, 871, 871, 871, 871, 0, 871, 871, 871, 5, 1372696600495980542, 2624270378392439838, 2586623102602467194, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 507, 871, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 1140374624731658210, 0, 871, 871, 871, 871, 871, 871, 871, 507, 871, 507, 871, 507, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 507, 871, 871, 871, 871, 871, 871, 13, 2408339488794725518, 638882978062548926, 3388615679268997330, 2874624779626854818, 13, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 2370116068878473522, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 13, 2102191470741606046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_7_8_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_0.l suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_7_8_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_0.r suffix1087 = some suffix1124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_0.r ([0, 275684865771304986, 0, 5, 5, 5, 5, 871, 871, 5879464529237650, 6881595398494762, 871, 5, 7707662736604534, 1585905823471630866, 1067851069607901506, 0, 871, 7496728286117158, 871, 871, 113389411441309218, 14539089520883282, 871, 871, 7092761412401826, 871, 1079831284641959934, 871, 871, 626332953793787482, 1680230897820892574, 871, 871, 7435198727175398, 365625302891624706, 620481800702353406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1124
  | decide +kernel

theorem ok_root_7_8_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_0.v) T1_6 T2_9 T3_7 T4_8 T5_0 suffix516 = some suffix1124 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_7 T4_8 T5_0 suffix517 = some suffix1124
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
            · exact ok_root_7_8_0_b0
            · exact ok_root_7_8_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_7_8_0_b2
            · exact ok_root_7_8_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_7_8_0_b4
            · exact ok_root_7_8_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_7_8_0_b6
            · exact ok_root_7_8_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_7_8_0_b8
            · exact ok_root_7_8_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_7_8_0_b10
            · exact ok_root_7_8_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
            · exact ok_root_7_8_0_b12
            · exact ok_root_7_8_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
            · exact ok_root_7_8_0_b14
            · exact ok_root_7_8_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
            · exact ok_root_7_8_0_b16
            · exact ok_root_7_8_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
            · exact ok_root_7_8_0_b18
            · exact ok_root_7_8_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_7_8_0_b20
            · exact ok_root_7_8_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_7_8_0_b22
            · exact ok_root_7_8_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_7_8_0_b24
            · exact ok_root_7_8_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_7_8_0_b26
            · exact ok_root_7_8_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_7_8_0_b28
            · exact ok_root_7_8_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
            · exact ok_root_7_8_0_b30
            · exact ok_root_7_8_0_b31

theorem ok_root_7_8_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_1.l suffix1125 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_1.l ([0, 3143844699671887878, 3207088230293139462, 3360927910695239686] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_7_8_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_1.r suffix1129 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.l T4_8.l T5_1.r ([3744596092489908230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_7_8_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_1.l suffix1130 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_7_8_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_1.r suffix1130 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.l T4_8.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_7_8_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_1.l suffix1130 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_1.l ([0, 3127715621614122146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_7_8_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_1.r suffix1132 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.r T4_8.l T5_1.r ([3299830331370767842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_7_8_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_1.l suffix1133 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_7_8_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_1.r suffix1133 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.l T3_7.r T4_8.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_7_8_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_1.l suffix1133 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_1.l ([0, 1, 2496039094026702854, 1, 2361129086017933318, 1, 1104278224625266694, 3035978271002886150, 3126455038062034950, 2450088579468431366, 2648757221922467846, 0, 507, 1255, 507, 507, 1255, 1255, 507, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 871, 1255, 507, 1255, 871, 1255, 1255, 1255, 3667942409989255218, 2320847066625995966, 2243767832686325766, 2928147018090864646, 1, 2315288496751996934, 2549906762848198662, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 0, 507, 507, 507, 507, 507, 1255, 507, 1255, 507, 1255, 507, 507, 507, 507, 507, 507, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_7_8_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_1.r suffix1266 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.l T4_8.l T5_1.r ([0, 1, 1, 2469664862677925894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_7_8_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_1.l suffix1270 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_1.l ([0, 1522224490698493974, 581596922247115374, 753015680806154462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_7_8_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_1.r suffix1274 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.l T4_8.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_7_8_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_1.l suffix1274 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_1.l ([0, 1821594253172666830, 1434355320670384214, 2236797120280842246, 6803104980669898, 1768957319346910190, 0, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 5, 1255, 3520722054183162198, 0, 2461074372312429730, 2129408037623532482, 2327443911580273346, 0, 507, 507, 507, 507, 1079893428734523626, 2579486294535041638, 5, 2218710566409597886, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 1255, 1255, 1255, 1255, 507, 507, 507, 507, 507, 507, 507, 507, 0, 1255, 507, 507, 507, 2742333161881669638, 507, 1255, 1255, 507, 1255, 1255, 1255, 1255, 507, 507, 507, 507, 507, 1255, 507, 507, 0, 507, 507, 507, 507, 507, 507, 507, 507, 5, 507, 507, 507, 507, 507, 507, 507, 507, 507, 0, 507, 507, 1255, 507, 1255, 1255, 507, 507, 507, 507, 507, 507, 507, 507, 2043891717928645874, 2652427890787873322, 0, 5, 692488409048485118, 507, 507, 1962190478694675646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_7_8_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_1.r suffix1393 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.r T4_8.l T5_1.r ([0, 3228094103965582514, 3399495193502999062, 1822738709740168850, 2363490670152182362, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_7_8_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_1.l suffix1399 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_1.l ([0, 6653365240616954, 7243269288884258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_7_8_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_1.r suffix1402 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_9.r T3_7.r T4_8.r T5_1.r ([1929611334681359350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_7_8_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_1.l suffix1403 = some suffix1420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_9.l T3_7.l T4_8.l T5_1.l ([0, 3508451182285521134, 3643902484728700934, 2936353729956327918, 3224628352819171334, 3874332511211353502, 4184720926428717062, 3004980144923211458, 3332978548464537606, 3832674767356904054, 4174992577200103566, 3287634131490194262, 3589375538443813286, 4544453330518836126, 4608626186152515134, 3607388914617226346, 4607782026928387706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1420
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
