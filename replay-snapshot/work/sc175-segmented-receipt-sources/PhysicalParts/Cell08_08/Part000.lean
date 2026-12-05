import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_8.v).add v.v) T1_8 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1318698327218320634, 7931261087176162, 7566515803752330, 0, 0, 1742080239216882590, 161413407948403922, 7829668555167626, 0, 0, 2857517453087349894, 3399229050051369498, 2787109413150792202, 2769050720870079106, 2337364107563014746, 936745564216228818, 0, 0, 1697853181195275734] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2336451257293599094, 1034972668240777222, 0, 0, 1079971124304971594, 1760508048110166974, 0, 2633438058958688262, 1930841479726731270, 926930069575749638, 0, 2120241056223487298, 0, 2760272301613128082, 0, 0, 2535522259247430306, 2472084775839836922, 3381000104344295946, 2012999089209752966, 3065282427275450994, 0, 2013105621142682106, 2139206178051599066, 0, 1346573602325265226, 1292529933847788654, 801638698966117210, 1976523726883134278, 0, 0, 0, 2714918515401116530, 3781802749524450170, 2489562612498763166, 0, 3501753384455642066, 5, 3663487876907145826, 3924739784920014326, 0, 2769710038671715406, 3526315476618299790, 3601430940713290490, 1959062295226388110, 1823507169582771162, 2822742357653138854, 0, 3610508475462851306, 3746606410184612178, 3934881902703418406, 3575038358089128362, 5, 3844362267814533178, 3816927077785934258, 4051571916597631154, 3236014841525181418, 3227896338880404202, 3465619154227174702, 3601805006795185230, 5, 5, 3609383186053732970, 3744913571528579482, 0, 3201274867879421930, 4097100682413537090, 3048689463128979674, 3084225352521795906, 3700414385781479402, 3952686436200749162, 3736940255573022442, 0, 3462175559672588762, 3970049516308011594, 4285847169249843538, 3780783063592607438, 3583539730455305286, 3735396048814742282, 3934047240594659906, 4159227307342437138, 0, 3128944526238304642, 4051756788524226810, 9, 9, 0, 0, 3546693025634913414, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix109 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 0, 0, 0, 5, 0, 5, 5, 5, 0, 3510787538950297986, 5, 3528265616194542314, 0, 3673075798287325474, 3389120272157120970, 3465945695935011178, 3645632163933592274, 3907228458970782410, 5, 3483449775557188018, 0, 0, 0, 4032678200373943454, 3510735297439537874, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix138 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3708479224086937606, 4185824484652474374, 4608590480280544046, 0, 4241186531367088134, 0, 4123801931025195950, 0, 0, 3899295177247823242, 3327172105439715334, 3156167553178210310, 3700944735557840902, 4043481498924535814, 3462351038688792910, 3435390670037062190, 3800418853956890630, 0, 3574679435490228258, 3282161659874908154, 3084417418903949318, 4034429451629851318, 3407835143120987978, 3318384508180370390, 3066322674633414386, 3583563489250870498, 3800470745802256966, 3137803883147470562, 0, 0, 2948800037850715218, 3548420267955015686, 0, 2669673377525929378, 2111367314686351402, 3418105372685152654, 2742371124016428570, 0, 3762962060736993194, 3555797087494870826, 2957115660762619238, 3780877447651441650, 4168293715569285338, 0, 0, 3353468196777629850, 4609096658176211406] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix185 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4158232342887325702, 4500061865830785030, 4607469365168457098, 4607276077979764346, 0, 0, 4455977587697543178, 3807195358092192418, 4571707784014895318, 0, 3907604267879372026, 0, 5, 3809892392388014086, 5, 4367793069983011694, 0, 3745613911131560570, 3335425704871197586, 3164659437352786450, 3110650533015198902, 4123635294832433042, 3663863022592187066, 0, 5, 2480460388664088346, 5, 5, 5, 3201219315991631770, 5, 3692842078284427742, 3345712736587281602, 2778181689224991726, 2598134014652978482, 3871583798269319370, 3862514116052654978, 5, 2741207371559737890, 0, 2354359204078164106, 5, 5, 3002981767692949298, 2409079024878884570, 2264936847329302754, 3362332953442671798, 2588049301817007098, 2461895104521051686, 4104548437968559034, 4230181879531462422, 3218052602088397410, 3172848844610215070, 13, 3664144497062365162, 3290064252812872146, 0, 3665010912573252406, 3362992660412269922, 3710961806438215838, 3291634356427277262, 3628054126922737930, 4556917152640218842, 3709681870578800970, 3372043840107095226, 3583167664113199154, 0, 13, 2984993757278430754, 13, 3344186612901775890, 13, 3245494449519020706, 2975076161678838642, 13, 3317314548626852154, 13, 3501152892891409410, 4546814839158406326, 3528649479778684150, 0, 2812990556341607934, 3127600870515023766, 2848861022928538482, 3082661175316073758, 0, 5, 3453238079307912594, 0, 5, 0, 5, 5, 5, 0, 1796256413291386746, 5, 5, 5, 2560694242372492258, 0, 2931769951926620654, 2697652620482442110, 5, 2903798314933688722, 5, 3291660744614331158, 2679638204600505070, 3655753023949727850, 0, 2436434487731869034, 2219927178962483106, 1652510455156971178, 1283364364237150282, 2678679163426053098, 2426305510782647750, 5, 1516593190642130182, 2967014543057380738, 13, 2373392871669290210, 2120847986984544058, 3200581598321494482, 2921156111276837554, 2697185593116490886, 2291289880523627822, 0, 0, 3218455800431255358, 2272833181189152390, 0, 1903563671099940318, 2299414640184008174, 2299879265460718934, 962720061998014462, 2623725064923447294, 2353350714699673406, 1633198305004011518, 1, 1867296206688055190, 0, 340973590768541694, 1007276877218185214, 2506631698084093950, 3253938698878721454, 4608200346216126282, 4608619071184589350, 1849380398715379478, 0, 1, 2722401272115503102, 3280398518376325118, 3996329087240421374, 4608234126167481366, 4607892801169225538, 4563697682257810022, 0, 3482964311042113534, 0, 3698749627094163454, 4607363347292978862] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix346 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4147821650733131594, 4508107924699884538, 0, 3482233497187479550, 0, 0, 2480146396196560622, 1655382956699619326, 1, 2137582553292078974, 3949663498713212954, 21, 4608452287782633854, 530401800625635326, 0, 1, 0, 4354986580370762830, 3787533826303838578, 0, 3716729605085544446, 0, 4129806899314339206, 4067663668677492734] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix370 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3967678308785080178, 4608104780305573818, 3852779608061765442, 3519372309168999250, 3636703299503131066] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix375 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 3573186849229072834, 3492693724673558466, 3443092444451826162, 0, 0, 0, 0, 3852436878261749330, 3645174997940037946, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add v.v) T1_8 T2_8 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_8 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix386 = some suffix508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_4 ([0, 2883908348422329110, 3715477635889866530, 3879035783415328814, 0, 3833635663480090798, 3679748754614195226, 4039737151996265294, 3163588239642587478, 0, 1471, 1471, 1471, 1471, 279, 279, 279, 279, 2793906587179848890, 2568621215903536730, 2524138952583812258, 2289881540655076906, 3001151206027383566, 2775848242565002442, 1471, 1471, 1471, 1471, 279, 279, 279, 279, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 3617985532421525510, 4013339998819438598, 3090994543105774558, 2748501343977543282, 17, 4607445413702086702, 3895621801146943042, 4003707866314761538, 0, 3564241163487375366, 363, 3717169976981450758, 1471, 363, 363, 3460904353722503174, 1471, 3707890699329335398, 363, 4211542131044421638, 363, 363, 3591139753279270918, 3680930554066235462, 363, 363, 3879193804711260166, 1471, 363, 363, 3591438151227797510, 363, 363, 363, 4580485277012168710, 363, 363, 3762153188098723846, 363, 0, 363, 1471, 1471, 1471, 363, 279, 279, 279, 363, 363, 1471, 1471, 363, 363, 1471, 1471, 363, 363, 1471, 1471, 363, 363, 363, 279, 363, 363, 1471, 1471, 363, 363, 363, 363, 3923983699317018630, 4580168618216558806, 3976686628124919082, 3517319466581010570, 3977170463825588846, 3499305556570523442, 17, 3814556913097164178, 3832570913122878054, 3251606718608394714] ++ tail) = some tail from by
      intro tail
      rfl) suffix508
  | decide +kernel

theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.l T4_0.l T5_5.l suffix509 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.l T4_0.l T5_5.r suffix509 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.l T4_0.r T5_5.l suffix509 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.l T4_0.r T5_5.r suffix509 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.r T4_0.l T5_5.l suffix509 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.r T4_0.l T5_5.l ([0, 13, 2019577842600572770, 1388836932832488098, 3054170558661506218, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.r T4_0.l T5_5.r suffix515 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.r T4_0.l T5_5.r ([1189530841258830974] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.r T4_0.r T5_5.l suffix516 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.r T4_0.r T5_5.l ([3062455733165008370] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.r T4_0.r T5_5.r suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.l T4_0.l T5_5.l suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.l T4_0.l T5_5.r suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.l T4_0.r T5_5.l suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.l T4_0.r T5_5.r suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.r T4_0.l T5_5.l suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.r T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.r T4_0.l T5_5.r suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.r T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.r T4_0.r T5_5.l suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.r T4_0.r T5_5.r suffix517 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.l T4_0.l T5_5.l suffix517 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.l T4_0.l T5_5.l ([0, 13, 3341678884617525954, 3080470140966591654] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.l T4_0.l T5_5.r suffix521 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.l T4_0.l T5_5.r ([2918428386818792638] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.l T4_0.r T5_5.l suffix522 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.l T4_0.r T5_5.r suffix522 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_8_0_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix523 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l ([2981602852195166514] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_8_0_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix524 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r ([2459132519611690174] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_8_0_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix525 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l ([3472283573663262618] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_8_0_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix526 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_8_0_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix527 = some suffix560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l ([0, 1471, 1937959436612823514, 1471, 13, 1471, 743, 279, 743, 2325303896881338394, 13, 13, 13, 2028602556731889610, 1722270044478458258, 2532504552443582130, 2244098546488797394, 1471, 1471, 1471, 1471, 279, 743, 279, 279, 1471, 1471, 1471, 1471, 1207, 1471, 1471, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix560
  | decide +kernel

theorem ok_root_8_0_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix560 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r ([0, 13, 13, 743, 743, 743, 743, 13, 13, 743, 743, 743, 13, 743, 743, 743, 743, 13, 13, 1307420476533910878, 13, 2036392288113708110, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_8_0_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix583 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l ([3508312816566961538] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_8_0_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix584 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r ([0, 13, 13, 743, 13, 13, 13, 13, 13, 13, 13, 743, 743, 3287636143685183810, 13, 13, 2729357292902951722, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_0_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix604 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_0_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix604 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_0_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix604 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_0_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix604 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_0_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l ([2315826381527607706] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_8_0_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r ([1820272282348571846] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_8_0_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l ([3242600352434587610] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_8_0_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix607 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r ([2783233148133837570] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_8_0_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix608 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l ([0, 1471, 3008412941210770386, 1471, 13, 1471, 1471, 1471, 1471, 3233592913553820194, 13, 1471, 1471, 1471, 1471, 1471, 3143520604209478702, 1471, 3332671651153853194, 1471, 687, 1471, 1471, 3314657406793878170, 3116499057750211590, 3458772457539946938, 3278628515562199826, 1471, 1471, 1471, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_8_0_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r ([2819261611561262486] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_8_0_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix640 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l ([3517319158441380082] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_8_0_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix641 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r ([3197563645362428786] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_8_0_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix642 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l ([0, 1471, 1471, 1471, 1471, 1207, 743, 279, 279, 1471, 1471, 1471, 1471, 363, 1207, 1207, 1207, 1471, 687, 1471, 1471, 363, 687, 279, 743, 363, 1471, 1471, 1471, 363, 363, 363, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_8_0_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix675 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r ([0, 743, 1739066435503710206, 1471, 743, 743, 743, 743, 743, 2099038063426297502, 13, 2693161207653473574, 13, 1469105861205012230, 1307099205709963262, 1471, 1945854103871815646, 687, 687, 687, 687, 687, 687, 687, 687, 2405027460203683670, 2189329289365692158, 1471, 2612350977960844838, 1471, 1685242841820839934, 1471, 2261334089715949262] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_8_0_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix708 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l ([0, 1471, 1471, 1471, 3652427267286927370, 279, 279, 279, 279, 1471, 1471, 17, 17, 279, 1471, 279, 279, 1471, 1471, 1471, 1471, 279, 279, 279, 279, 1471, 1471, 1471, 1471, 1471, 1471, 279, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_8_0_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix741 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r ([0, 3107491978762984314, 2828268862280187222, 3368700551101307410, 13, 743, 743, 279, 743, 3062456050940558202, 13, 13, 13, 1471, 2603089146788789758, 3269621530762529338, 3008412795600985102, 1471, 2900589892801142006, 3431750731563547290, 3215578026934877222, 743, 743, 1471, 743, 1471, 2963376645127339334, 3350686032500316858, 3179549298383985666, 1471, 2747370988755754430, 1471, 3107491747354303598] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_8_0_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix774 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l ([3152527905814498082] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_8_0_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix775 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r ([2873304746566434062] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_8_0_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_8_0_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix777 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r ([3152527631607217002] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_8_0_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix778 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l ([2801247649462438850] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_8_0_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix779 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r ([2287837335637319422] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_8_0_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix780 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l ([3341678978470226218] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_8_0_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix781 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r ([2981391043100859330] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.r T4_0.l T5_5.l suffix522 = some suffix782 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_8.r T4_0.l T5_5.l suffix523 = some suffix782
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_8_0_5_b20_b0
            · exact ok_root_8_0_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix526)
            · exact ok_root_8_0_5_b20_b2
            · exact ok_root_8_0_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix560)
            · exact ok_root_8_0_5_b20_b4
            · exact ok_root_8_0_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_8_0_5_b20_b6
            · exact ok_root_8_0_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_8_0_5_b20_b8
            · exact ok_root_8_0_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_8_0_5_b20_b10
            · exact ok_root_8_0_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_8_0_5_b20_b12
            · exact ok_root_8_0_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_8_0_5_b20_b14
            · exact ok_root_8_0_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_8_0_5_b20_b16
            · exact ok_root_8_0_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
            · exact ok_root_8_0_5_b20_b18
            · exact ok_root_8_0_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
            · exact ok_root_8_0_5_b20_b20
            · exact ok_root_8_0_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
            · exact ok_root_8_0_5_b20_b22
            · exact ok_root_8_0_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
            · exact ok_root_8_0_5_b20_b24
            · exact ok_root_8_0_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_8_0_5_b20_b26
            · exact ok_root_8_0_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_8_0_5_b20_b28
            · exact ok_root_8_0_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
            · exact ok_root_8_0_5_b20_b30
            · exact ok_root_8_0_5_b20_b31

theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.r T4_0.l T5_5.r suffix782 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.r T4_0.l T5_5.r ([0, 1086361466200235958, 2260815686987480574, 2450564190113373590, 2909482777306995926, 1820438551448264366, 2558465871957728582, 2297705458158279982, 1954922524127010782, 2711175100295765414] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.r T4_0.r T5_5.l suffix792 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.r T4_0.r T5_5.l ([0, 3832571329314743402, 3332671788274935890, 3368700276617550346, 3859592536974345746, 3413736264360089986, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.r T4_0.r T5_5.r suffix801 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.r T4_0.r T5_5.r ([0, 13, 3089477177410993130, 2720648024853322886, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.l T4_0.l T5_5.l suffix806 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.l T4_0.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.l T4_0.l T5_5.r suffix806 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.l T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.l T4_0.r T5_5.l suffix806 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.l T4_0.r T5_5.r suffix806 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.r T4_0.l T5_5.l suffix806 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.r T4_0.l T5_5.l ([0, 2801247546169535510, 2458974000816205358] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_8_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.r T4_0.l T5_5.r suffix809 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.r T4_0.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_8_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.r T4_0.r T5_5.l suffix809 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.r T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_8_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.r T4_0.r T5_5.r suffix809 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.r T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_8_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_0.v).add T5_5.v) T1_8 T2_8 T3_8 T4_0 T5_5 suffix508 = some suffix809 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_8 T4_0 T5_5 suffix509 = some suffix809
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_8_0_5_b0
            · exact ok_root_8_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_8_0_5_b2
            · exact ok_root_8_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix515)
            · exact ok_root_8_0_5_b4
            · exact ok_root_8_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b6
            · exact ok_root_8_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b8
            · exact ok_root_8_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b10
            · exact ok_root_8_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b12
            · exact ok_root_8_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b14
            · exact ok_root_8_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_8_0_5_b16
            · exact ok_root_8_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_8_0_5_b18
            · exact ok_root_8_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_8_0_5_b20
            · exact ok_root_8_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
            · exact ok_root_8_0_5_b22
            · exact ok_root_8_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_0_5_b24
            · exact ok_root_8_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_0_5_b26
            · exact ok_root_8_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
            · exact ok_root_8_0_5_b28
            · exact ok_root_8_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
            · exact ok_root_8_0_5_b30
            · exact ok_root_8_0_5_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
