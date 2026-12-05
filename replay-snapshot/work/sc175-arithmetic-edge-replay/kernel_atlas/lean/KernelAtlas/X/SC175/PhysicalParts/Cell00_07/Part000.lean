import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_7.v).add v.v) T1_0 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1164956160667688950, 1317884904742576126, 2641862617710526462, 2569725824123871230, 0, 7275609384725234, 1237126726444501074, 7196573597870602, 7619738684259926, 7443859605782310] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2083497743220743270, 2092548690911698294, 2687066667061616286, 3699592752075193518, 3645857419576265666, 4510057024075077698, 4609487440846444610, 4608076892728358698, 3799228051829561090, 4276899368113542602, 4439170602984648710, 0, 393655946907068618] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix23 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 3434242401378507194, 3871232174082496362, 3564238472751024698, 4609003690987550330, 4420256653892470522, 4536804886722651330, 4063835593762493750, 3859590102839618018, 0, 0, 4609620297572733986, 0, 3859590983140746490, 4607409659950736646, 0, 4520252558949749166, 4609876062615482478, 3718207857302577158, 0, 3889220570693926918, 3360677918000185350, 1175988617973776390, 2847501356676497414, 0, 0, 0, 0, 7708650763012994, 620396051545500402, 701442720076295230] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix54 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3398389904437155554, 3988484111902708726, 3735165124106671618, 4077763249285850530, 0, 0, 0, 4130360780298715254, 0, 4501024463064801286, 0, 3834587959716438022, 1, 0, 1, 0, 0, 0, 1993259172068100834] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix73 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 3056028920180539398, 3443936809252734442, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix80 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 3637441536783069190, 3574576219610534702, 4547432921139273942, 3754060825860972550, 3916577267025519502, 0, 0, 3289908959512559622] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix89 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1675335864036652242, 13, 0, 0, 3245611053134135302, 0, 3791913123656368134, 3692666918166732806, 4008200653920297126, 4071215899156357126, 1, 3485071172547862534, 3417411711255683078, 0, 3864084413871583718, 3774012438902333774, 3990185812735787694, 3972171423285723646, 3746990960671433778, 3512312002631528454, 3309553391569387526, 3773723348265086982, 3855077858014990750, 3566417157248770054, 3548833195551232270, 0, 4608741192634344238, 4176062039588380678, 1, 0, 4016988063495208966, 0, 3945149834618618222, 3503796607129207774, 17, 3363623353350348806, 3093969766947160214, 0, 4608459975465062782, 3923799231250964486, 1, 0, 8828059241162978] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_7.v).add T3_7.v).add v.v) T1_0 T2_7 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix132 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix135 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 0, 2848852227037096394, 13, 3217804349021284722, 13, 0, 3190518868433045962] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix143 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 3852803100752070442, 0, 3654152135821543498] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix147 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([4015031441260371974, 4329666568710299806] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix149 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([4607909422921351550] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix150 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix152 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([4050092479228616710, 0, 0, 3765005153815306646, 3746990867276685606, 3972171286081511982, 4026100807334854662, 4026214585078809030, 4269390462749066166, 3444652361017933830, 3318516550522871814, 3710373809760190470, 0, 3503798208887463974, 3593869892373217534, 1, 4547522924305604774, 4609149280930304762, 0, 13, 3444879887052727346, 3963163382301434930, 3909120324601652174, 3453834309371692626, 3557126830301456026, 3819012907291021326, 3521714068806316038, 3003324813573928026, 3174074571673117874, 0, 3319149953689600678, 3012905059113718046, 3373193690509713454, 3247092591630410046, 3557840785773461630, 3373192664172286454, 3701576268927661098, 0, 3166027584000327966, 3030919255851831854, 3120991613664149702, 2949854492791669206, 3175034255196422678, 13, 3120991119948431814, 2922832246760084222, 3427236722904637782, 3274114009106440774, 3400215159676231918, 3229078047376957926, 3521811851432583734, 3346170980634166102, 3485783123317522918, 3274113464090092294, 1, 2931840334674710726, 1, 2841768385244721254, 3075955316839518302, 2895810846430433726, 2994890609597116430, 2769710151521055078, 3319097778728763398, 3184042257127710942, 3228920284831088646, 3111984714805502070, 3467768913644396614, 3265106427885101470, 3382183023220408326, 4169088795392184326, 0, 2706659713507119894, 13, 3075955256118436710, 2976876098868921102, 2661623708375012442, 3093968834616423602, 2967868122548135010, 13, 2715667170309059094, 2562544834698416582, 2625594276166898534, 2427436004416271126, 2967869114203370006, 2688645529301545854, 2841768376369508798, 2499494405291242294, 2958861060569117502, 2562403057828181314, 2975749062482076690, 2328339022666667218, 3664505135971468674, 13, 0, 3882098821234500510, 13, 3792027017875153750, 3345871063810106706, 13, 3048932856332300534, 2634126401178268678, 4116286001958953078, 3327548802078921826, 4609329291847254494, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 3537542330269722602, 2803446794798246274, 0, 13, 2732598662511294202, 2570592221362476698, 13, 0, 2814059279637530378] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix285 = some suffix485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([3976684864902079850, 4419282189764943878, 0, 0, 4098272222485389702, 4197350796222833582, 3403166393294004230, 4124827610835968006, 0, 3408912662953165782, 0, 17, 13, 3503797762294620654, 3301135452612190926, 17, 3566847744991445782, 3355178111542248446, 3337163764781908934, 0, 17, 17, 3030918397264848170, 2949853664319685874, 3837062886020596598, 3228839046677505506, 3638446710517843498, 3084028967353698290, 3746796984599815618, 3075206486228314034, 3264929957480914950, 0, 3084962842586890342, 2868789725449118078, 3066947976135663990, 2823753106682024630, 3382200795727708310, 3166027695744688526, 3111984543371321654, 3454257986252456342, 3202055930395493046, 3427236440237384022, 3139005613139673718, 2733682037317832710, 2634602248792166678, 1, 3021912773998960662, 2913738490978672646, 3265001566706769926, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 3174859282942558214, 2305171332072550406, 0, 2562544551398175438, 13, 2859782534536757958, 2472472558620054562, 2742688995978568310, 17, 2823752994828239906, 2346195091752998394, 2688645083542914022, 2121076683245336002, 2400415291264078198, 2220270507666264790, 2688646040796590438, 2265307267852530422, 2544530913064136974, 2022112944039776950, 0, 139, 1914026368182121262, 2130199455221576262, 1850975982055994126, 139, 13, 139, 139, 2130199429296567030, 139, 151, 139, 139, 139, 139, 139, 1877997691430662838, 139, 1814947305304543894, 139, 139, 139, 139, 139, 151, 139, 151, 139, 139, 139, 139, 2022111909162661018, 1477176794978283838, 1706860030004417650, 1886451371290603670, 0, 2625594783450178462, 2265307156933763598, 1472672978464969786, 0, 3710962370837627678, 3300967009124517098, 3292126935846700138, 2490151950733374326, 3853076643695722758, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 3485782832236781614, 0, 139, 139, 2668409174922488202, 0, 13, 2552832909734717170, 13, 0, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 1921823186705610818, 2147464963033167370, 1642652786559735874, 13, 1992895619171723922, 0, 0, 0, 2696921709237749810, 2390808876282120250, 2129723242945947418, 1211349559287965474, 2318025604838557970] ++ tail) = some tail from by
      intro tail
      rfl) suffix485
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix485 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([0, 0, 1543912244598016546] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix132 = some suffix488 := by
  have h12 : allH [] run_root_7 suffix488 = some suffix488 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix488 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 2902147754939632466, 3307128674034846554, 3325829167426554634, 0, 2992026233449032530, 3324861597576227698, 3324663685508565858, 3472279813607869846, 3422740380823456982, 13, 0, 0, 3968731209199250090, 0, 3842155430559845130, 3769763585012591386, 3499302115453062206, 3395719452788919186, 3591136925367774026, 0, 4608565015284482878, 4608239504230503254, 0, 4598181407693767630, 3868597898852066954, 3580368200596440946, 3431749232773015458, 0, 3986587276790601794, 0, 0, 0, 3825086611497003074, 0, 3253446117872118186, 4210870495059392610, 4581000855371466250, 4608853993309881490, 0, 0, 3253762777354774890, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_7.v).add T3_9.v).add v.v) T1_0 T2_7 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix534 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix534 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([3904678059728350214, 3598582818942077890] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix536 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 3670438970272737850] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix538 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 4607259465707259650] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix540 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([3377705994135464122, 4607409659950736646] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix543 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([1738394300626595582] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix544 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 0, 3628002889763747626, 4484415773741150950, 3771573415857067402, 4285598933599408134, 0, 4259512758987919366, 3538221384992743430, 4277224158377811974] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix554 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([0, 0, 3582833411975509842, 3443028309773924394, 0, 3915695163761440770, 9, 4411091121761843258, 4428542604350585570, 4050767967753443522, 4392636918576060938, 4086629639436965818, 4518913844793309082, 4437224683238062730, 4302679275716032610, 4527375660435372514, 0, 3852961428478039682, 3726799066436523802, 13, 4042191777312609890, 3808294868270585098, 3798918232907560770, 3637043733388817946, 3672791055305340690, 4285051905131714522, 3952137377077016170, 4014791947447736410, 3762907028133336874, 4014976665862600170, 3861792706048439978, 3708916609574016466, 4285245419668927834, 3997402072205538230, 3987919883659130514, 3781097348847195434, 4014642414227085186, 3798777495670912674, 4527964861505730362, 4168169421694252402, 4239708045962885114, 3942910275739948666, 0, 13, 4041259390995208938, 3771509606891002154, 13, 4068395338144791074, 3978411306892458234, 3726192135900617074, 4338189103187991098, 0, 13, 13, 3609696680048531434, 3501838987678537450, 13, 13, 13, 13, 3798592777381836994, 3618730267607496634, 3627429603522590994, 13, 3735630343981774658, 13, 3762669533797881714, 3618862209279653434, 3582463976236308514, 3483675055730259730, 3888497644396771306, 3708643930598045474, 13, 3987488874991982722, 3762704718195119938, 3780296904130517242, 3618527957644130274, 0, 3960783936375208010, 4563430725591759258, 4185691238801528818, 0, 4059458507734825418, 3789611966448072866, 13, 4320253869641456098, 3978508064066607210, 4068061086991571474, 3807344890190559450, 0, 4527675088534763234, 4509528345196623826, 4536044545183316362, 0, 4032788754408674842, 3852961428939355402, 4537253570646373382, 4276581268696371646, 4239919152627430810, 3988183766919558110, 3969755951853491722, 4536699725574829706, 4492217488615912446, 4545592197898041186, 4185902345470277002, 4546085243269935822, 4339526462668091398, 4554933692136420402, 4294331784633274838, 4528035566066856638, 4563325499455043258, 4545908840675144722, 3968555422050154994, 0, 3744787077035996650, 3960616811161441994, 3780895038892217674, 3744382456606037946, 3609661496137791082, 3861599192178112186, 4248345809600100402, 3960651995575457434, 3996117842490054866, 3780446438013859698, 4239576105259611610, 4005951875025744886, 3789655947718505842, 4563153640881125290, 4239593697504359842, 4005327352245008074, 4608164132988778322, 4508538639461734834, 0, 3465862967251293850, 3380109856536995754, 0, 3520134861273838898, 3591998941022082626, 3817557154659218006, 3646253243101869062, 3907312487505597466, 3736061352581870938, 3583167663904642186, 0, 13, 3492840584500049650, 13, 3520029308291757370, 13, 3573755844270175874, 13, 3600865402947827266, 3483982919044814218, 3492699847154276090, 13, 3362482486279669394, 3501407979262961738, 0, 3888858284143613618, 0, 3600724665191012306, 13, 3744690319694010202, 3573826212972369562, 3618536753728739306, 3483683851781322554, 21, 3816316905073162522, 3618501569339816026, 0, 3627570341656778362, 0, 4024775557160480774, 3826414820491940438, 1, 4168450897224651326, 3934131775314850834, 3754313245938578158, 4024590882332815366, 4357487955829223430, 4231255001604567574, 4024546815934885966, 3700552315979071494, 0, 3655119705019225094, 3556304396183868134, 3519888570937603394, 3699768672939988450, 3762889436467377490, 3619073315763901514, 3627693486816556618, 3510881371640943970, 3853269292664910382, 3672966977920676846, 3987928680431645678, 3817214107316572782, 3807670346219623754, 3672958181794132990, 3709303638354563854, 3825086610445424546, 0, 4140831164866401730, 21, 4527788906287985722, 4222133453132182118, 4609680653522391222, 0, 3942620004896691898, 3735832654314272162, 3789436045074159482, 3618659899265955466, 4275253058205317242, 21, 4068078679521474826, 3807362482644989946, 4248521731947083194, 3987849515577685034, 4041294576621221586, 3825623172069578098, 4607890647385348106, 4356353036289594930, 4463704953386252522, 4122139467571566418, 0, 3573984542881707242, 3483824589471053274, 3618571938318882610, 3799102951741919990, 3654882210599941210, 3870465654296770066, 0, 3816994205468140890, 3672703095996442730] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix787 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 3028415669012069042, 0, 13, 13, 13, 13, 13, 3388527717441751650, 0, 3627262478174582818, 3869009900968721146, 0, 3118962650934634690, 0, 13, 13, 13, 3690189727428901242, 13, 3289949903302142282, 0, 3510520731759875874, 13, 3663458401212651114, 0, 3663282479100508202, 3519510338811778890, 3896915505628649866, 3681208916671322266, 3870078626094766018, 3681420023155619458, 17, 3932935506831456322, 0, 3717272898322478882, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix824 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix534 = some suffix825 := by
  have h12 : allH [] run_root_9 suffix825 = some suffix825 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add v.v) T1_0 T2_7 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix825 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix825 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix825 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix825 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix825 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix825 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix825 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([3098484701378586578, 3387489768968569854, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix829 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([3044644450239924594, 3073341050696820434, 3493038065086677374, 0, 0, 328769811559968262] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix835 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0, 0, 0, 9, 9, 9, 0, 4537984083283473650, 4609813408525505294, 4133012279823626246, 3565182275730359482, 3417297645396738054, 9, 4609795662081159934, 9, 9, 0, 9, 0, 3915380551698609858, 9, 9, 0, 4600551651047108870, 3736379519296245766, 3628013412433318406, 3101601855690940422, 4293541959571265026, 4609497132024271094, 9, 4132434330547699718, 4258067583447355398, 1, 3452127247839899654, 2894163834684473350, 4446304153764754522, 4257970715136471046, 3464749434790692322, 3546570736022552582, 2713668330277422946, 2957505748363739646, 0, 3091689949848643314, 0, 0, 0, 2813485580344754182, 1, 2975158285203873798, 3688293588908957702, 4087152319464947718, 3119098980903613382, 3407811249881224190, 3110360073010243818, 2452588236642535874, 727067706135964790] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_9.v).add v.v) T1_0 T2_7 T3_10 T4_9 v

theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix891 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix891 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_1 ([0, 2866534668838029842] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_10_9_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_9.l T5_2.l suffix894 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_9.l T5_2.l ([0, 3924764879146678658, 3582034172622232554, 4131815313932835554, 9, 9, 0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 3906275448664292234, 9, 9, 3978535692144285898, 3590724995996081066, 0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 759, 559, 559, 559, 559, 559, 559, 559, 759, 559, 559, 559, 559, 559, 759, 559, 759, 559, 559, 559, 559, 559, 0, 559, 559, 559, 559, 559, 559, 559, 2703754386117266614, 0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 9, 3941943902222170954, 9, 3027943027334982782] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_10_9_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l ([4384729230974129810] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_10_9_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix997 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r ([4006866668003636206] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_10_9_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix998 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_10_9_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix1031 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r ([0, 559, 559, 13, 559, 559, 559, 559, 559, 3663968574314419546, 559, 559, 559, 559, 559, 559, 3628133291627066386, 559, 559, 559, 559, 559, 559, 559, 3708995774537069826, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_10_9_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix1060 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_10_9_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix1072 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r ([0, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_10_9_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix1075 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_10_9_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix1106 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_10_9_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix1127 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l ([4249050079819290914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_10_9_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix1128 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r ([4312662841153345146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_10_9_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix1129 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l ([4284990332052617762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_10_9_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix1130 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r ([0, 559, 3906740741215860506, 3753847052572177978, 559, 559, 559, 559, 527, 527, 527, 527, 559, 527, 559, 527, 527, 527, 527, 527, 527, 527, 527] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel

theorem ok_root_10_9_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix1153 = some suffix1154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1154
  | decide +kernel

theorem ok_root_10_9_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix1154 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r ([3952851109108312114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_10_9_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix1155 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_10_9_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix1171 = some suffix1190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 527, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1190
  | decide +kernel

theorem ok_root_10_9_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix1190 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_10_9_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix1223 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 3808505975291662662, 559, 3781396416555217422, 559, 559, 559, 559, 559, 3907286099578884814, 559, 3871195729908691814, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_10_9_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix1252 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 319, 559, 559, 559, 559, 559, 559, 559, 319, 559, 559, 559, 559, 559, 559, 559, 319, 559, 559, 559, 319, 559, 559, 559, 319, 559, 559, 559, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_10_9_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix1285 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r ([0, 559, 559, 319, 319, 559, 559, 319, 319, 559, 527, 319, 319, 559, 559, 319, 319, 319, 319, 319, 319, 559, 559, 319, 319, 319, 319, 319, 319, 559, 559, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_10_9_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix1318 = some suffix1348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1348
  | decide +kernel

theorem ok_root_10_9_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix1348 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_10_9_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix1374 = some suffix1407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1407
  | decide +kernel

theorem ok_root_10_9_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix1407 = some suffix1440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 319, 559, 559, 559, 559, 559, 559, 319, 319, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1440
  | decide +kernel

theorem ok_root_10_9_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix1440 = some suffix1441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l ([4347795329324382290] ++ tail) = some tail from by
      intro tail
      rfl) suffix1441
  | decide +kernel

theorem ok_root_10_9_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix1441 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r ([4609689473494365362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_10_9_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix1442 = some suffix1475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 527, 4554067430514621106, 527, 559, 559, 559, 559, 559, 559, 559, 319, 559, 559, 559, 559, 4535956481064827562, 527, 4571967565739326130, 527, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1475
  | decide +kernel

theorem ok_root_10_9_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix1475 = some suffix1508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r ([0, 527, 527, 319, 319, 527, 527, 527, 319, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 527, 527, 527, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix1508
  | decide +kernel

theorem ok_root_10_9_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix1508 = some suffix1519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1519
  | decide +kernel

theorem ok_root_10_9_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix1519 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 527, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_10_9_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix1537 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_10_9_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix1567 = some suffix1600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r ([0, 559, 559, 559, 527, 559, 559, 559, 559, 559, 527, 527, 527, 559, 559, 559, 559, 559, 527, 559, 319, 559, 559, 559, 559, 527, 527, 527, 527, 559, 559, 559, 527] ++ tail) = some tail from by
      intro tail
      rfl) suffix1600
  | decide +kernel

theorem ok_root_10_9_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_9.l T5_2.r suffix995 = some suffix1600 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.l T3_10.l T4_9.l T5_2.r suffix996 = some suffix1600
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_10_9_2_b1_b0
            · exact ok_root_10_9_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
            · exact ok_root_10_9_2_b1_b2
            · exact ok_root_10_9_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
            · exact ok_root_10_9_2_b1_b4
            · exact ok_root_10_9_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_10_9_2_b1_b6
            · exact ok_root_10_9_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
            · exact ok_root_10_9_2_b1_b8
            · exact ok_root_10_9_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_10_9_2_b1_b10
            · exact ok_root_10_9_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_10_9_2_b1_b12
            · exact ok_root_10_9_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_10_9_2_b1_b14
            · exact ok_root_10_9_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_10_9_2_b1_b16
            · exact ok_root_10_9_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_10_9_2_b1_b18
            · exact ok_root_10_9_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
            · exact ok_root_10_9_2_b1_b20
            · exact ok_root_10_9_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
            · exact ok_root_10_9_2_b1_b22
            · exact ok_root_10_9_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1441)
            · exact ok_root_10_9_2_b1_b24
            · exact ok_root_10_9_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
            · exact ok_root_10_9_2_b1_b26
            · exact ok_root_10_9_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
            · exact ok_root_10_9_2_b1_b28
            · exact ok_root_10_9_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_10_9_2_b1_b30
            · exact ok_root_10_9_2_b1_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
