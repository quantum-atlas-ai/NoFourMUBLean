import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_11.v).add v.v) T1_1 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([4607732551254851198, 2731268833468751150, 3870186467938541142, 0, 0, 4607882230479281838, 1, 2380155025226735078, 3536929183412264774, 0, 0, 21, 0, 772351241728602110, 4545771387270374866, 21, 4427045273452004426, 4554193676403984242, 0, 0, 4608548026108972054, 0, 3424753351051452294, 2109921867438497390] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([51970275113918462, 6134637383634558, 680051479617589214, 2126093841253138430, 4220795041129619454, 0, 4607918242983190102, 0, 4607240699569729070, 762021656084590590, 2180549976152489982, 3473047926506209278, 4607523765928423054, 0, 4607549150573309302, 4418037292662999874, 21, 4273923006262814138, 4022733336569949162, 4608104565691344986, 4608148576909620078, 0, 0, 4438678636897452966, 0, 21, 4608085849323370006, 4609709457429661346, 0, 4609338923088857250, 4518129425752174598, 0, 3483273392514918170, 9, 3743629555469404146, 3805549040186173514, 3589376846038951450, 0, 4607310874468100054, 0, 4608538053900389018, 4501674318091267686, 4050601528935370750, 17, 4607892241327180498, 4156828342610988134, 0, 0, 0, 2945669673195846186, 2035634145500519394, 3653591548998756962, 3481921908041661762, 582164937544038426, 194323009010399690, 9, 177377102746279014, 4422541917279421994, 17, 2936354959298390538, 3895620481506769630, 1130412300285449434, 1004311029967656722, 816022342139205714, 302031400020736466, 0, 1325067866104569854, 4810944823630586, 5844278642883790, 17, 1864497394757864346, 17, 112598466294643434, 211677280516938594, 0, 17, 17, 0, 17, 17, 1378109661700798226, 0, 17, 17, 17, 17, 0, 1369101452977454214, 17, 0, 3843780861301959490, 3127805561041742346, 4445060594098580426, 3877774810190948978, 0, 0, 4609119174655892966, 4365194367348092926, 0, 3425113144414334222, 0, 9, 2056326600691371374, 9, 2713113789869583422, 2135839510631206662, 9, 2326287620484754886, 9, 366229365961923694, 9, 0, 1587626715283828582, 358039507573145006, 1576777242094022654, 1234160382993571838, 1848518988941119446, 5523461648391462, 5320860042386726, 556039595862703534, 6239870447443646, 2605361633167502366, 1857271771513179654, 9, 4607479876504685542, 3999202724256702218, 4102989366455746558, 2972383143037300358, 0, 3179549193973074258, 2549044898777524770, 2927347604987744158, 1297441309681293354, 851188994002295130, 635772803290340510, 17, 17, 1657332941248829602, 0, 2197763887634934458, 17, 2197764015401668318, 1819461355248897638, 752109407474047530, 725087526527081146, 4723489596374494, 4679045975072182, 17, 508915369394429718, 17, 17, 17, 1423145511777507682, 17, 2684628626164502182, 1684354392065052318, 2936354654481206258, 2332872081876397002, 3054195894672330038, 2431951611936607750, 0, 671044008053931886, 1585274587311745986, 1206972566043545022, 2546266396456120286, 0, 2911140691639094782, 2000661896345890814, 0, 1885023437685112830, 1605273366854639614] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix195 = some suffix242 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([6661805881183486, 0, 0, 2824353280683622398, 2495001711520197554, 2026626810172845158, 2224785425118145846, 2594080911366688406, 3509076868833799574, 3841578544261322314, 0, 0, 599515308264184506, 4635263212698766, 1576268104948029514, 1206972678073866802, 0, 4696518539345054, 1085375376599857874, 0, 0, 1217620432399760398, 5409275563785726, 789963125623365022, 1103390606886362002, 653030284131073078, 1397118265434500422, 157828293456158438, 5417866701945610, 1549246248906734670, 1477215488495083270, 0, 5426516388551950, 463878962694814798, 373806875884575814, 4828700049915342, 4969197456186622, 5373791965502274, 5782681190235050, 1067361311776792054, 4538712498412902, 0, 501064839107252134, 0, 5532318339870318, 925370336903704574, 6188005448224398] ++ tail) = some tail from by
      intro tail
      rfl) suffix242
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix242 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 0, 0, 3036842327472557078, 3598829109135167038, 0, 0, 0, 2747201832062102598, 17, 2963654436051897734, 3107489136665980190, 2558050141099887602, 2720180320029715370, 2467978328672595166, 0, 3170540231201385638, 17, 2630108473255382078, 0, 0, 17, 17, 17, 0, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix271 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 1614465695451927666, 7897794181722742, 8134266582918842, 8625799652428082, 2702274122623043106, 0, 1793738868440462206, 2361535468852564502, 0, 8635601002943390, 468370364807968810, 0, 13, 3451542928556256342, 0, 0, 13, 13, 2369399187405491750, 2523889366274444010, 0, 3116715250571472806, 2828265676410285686, 3125504037518405014, 3234728031744740526, 4499101042856783630, 2441236879134469950, 2846280160718360270, 2586807819544710182, 0, 1730081554458287326, 2152725492030614966, 2017618211702983702, 2343226412018932314, 2045043351719246090, 1810926445433556534, 2019424635467234050, 0, 2576064702725483774, 2873302810497707150, 17, 17, 4607966041534072682, 0, 607, 607, 4517116084603446602, 4607518677547210406, 2242797621857341038, 2621100716103437710, 2098683047819250958, 17, 3968511403051973066, 4607825307552185018, 2134780998049234006, 4427044151384381618, 0, 3217742775818106242, 0, 3754709069000913938, 3281225385005543726, 3582878362042889330, 3081891515408408486, 0, 2152726234648612278, 2179799401738223246, 3622600959974176898, 0, 0, 0, 2882309958170881270, 17, 4607417517549197614, 0, 4075763190598213370, 4608511621301791114, 0, 0, 2585072185424164666, 0, 2458971704918976594, 17, 1945560557284743706, 17, 3009936611665244198, 4513197828297716594, 2990784364641456134, 0, 0, 2559019152819876534, 0, 0, 3932010614418829950, 3188555190130788998, 3108955173112772154, 2738926020622021706, 0, 0, 2630109425791596298] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix372 = some suffix391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3359693316506691794, 3396804830317872362, 2893672639085301766, 2155969753052594182, 1319553222669922438, 1044832442884847114, 2964151403807245626, 2614053664740671494, 2173649840534945798, 1670314835989032966, 1436645250112410770, 0, 0, 0, 0, 0, 2855289432627812282, 2747202835974534842, 2774224647157300138] ++ tail) = some tail from by
      intro tail
      rfl) suffix391
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix391 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2892536546875911950, 2822868239495749638, 3571477647259558630, 2947512778663428102, 2786271356619505670, 2841286742569836550, 2751064739372483574, 3170868386781602914, 2812404944570064902, 1, 2750712819688669190, 3057740410981728262, 3698987937191424382, 3154281090369843206, 3287634781289715674, 3143519361969297050, 2639116658692676330, 2675145172688394794, 2323865143503310454, 2540037441019710734, 2405976589723799278, 2819436762012004350] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix413 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2568726932225998646, 2955552449236729854, 259233795994033622, 7102190419209218, 0, 422449648276347530, 3037171364183261190, 0, 3074177334795472910, 2821368824716526054, 0, 2318684529065148422, 17, 1480584402902718442, 2156766822509269358, 1080862666916787770, 13, 1966476543451890646, 287984082105230954, 0, 17, 0, 0, 2364080044083191814, 2854532926313713670, 0, 1355581041379066922, 17, 2373288291327938566, 17, 2940117622763134982, 2714134821283733510, 1526719436921880710, 2660728187036426246, 1346574804356366390, 0, 17, 2364386194217575054, 684545288746821234, 1796933778324796070, 1941048128554248394, 0, 0, 3590558282545985794, 0, 2801246021948381714, 0, 0, 2242800055011281842, 17, 2775804150428945462, 1901037793687793662, 2377908623001792430, 2037197130154622590, 2091978656063261734] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add v.v) T1_1 T2_11 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix468 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([3082120050132393614, 1425525018321755082, 132992526637669526] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix471 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([1876174865782807010, 1142475463784929850] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix473 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 2983383590525474290, 2892819488880276794, 3018502198150567938, 0, 0, 1714142147940194690, 5, 1471822571195341074, 5, 1299653468281117114, 0, 13, 1533453680396384618, 2829069710471993754, 1911263073503550242, 13, 13, 13, 13, 197401917289404850, 2307720415167912242, 1272780734385363602, 1408241280009377226, 8531590070524114, 0, 531422928789871290, 8416540019247770] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_11 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix501 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix501 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix501 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix501 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix501 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix501 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix501 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix501 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([0, 3762453412449996806, 3581755805618348038, 3751929497033888954, 4175381687436541958] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_8_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_8.l suffix507 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_8.l ([0, 4473353702350254086, 3020884827504120214, 3196586570212700166, 3635415409701689074, 2507276669635531610, 3421524595604332550] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_8.r suffix514 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_8.r ([0, 1769911173656598338, 17, 2697651795070304966, 17, 2958385593878648354, 1905018278066853986, 2035625685330350930, 17, 2756201166165328086, 0, 17, 1267, 1267, 1095, 1095, 1095, 17, 1095, 1267, 1095, 1990022139838731646, 414328394139212806, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 0, 1267, 1267, 1267, 1267, 1267, 1267, 1095, 1267, 1095, 1095, 1095, 1267, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 2103177159096189678, 17, 2166227211107157266, 1373593925165131698] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_8_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_8.l suffix587 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_8.l ([0, 1, 4096253714084306950, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_8_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_8.r suffix591 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_8.r ([0, 3264559981586268310, 2562244730056786782, 3381248952087773990, 2606990455650100626, 3066032162083144598, 3120225603591929862, 2274313729794302478, 1, 2994405842242129926, 0, 1095, 1095, 3219057792424346142, 1095, 1095, 3925467625578021342, 3308887892740285302, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 0, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1095, 1095, 1095, 1267, 1095, 1095, 1095, 1267, 1095, 1095, 1095, 17, 1095, 1095, 1095, 1267, 3628626311761199110, 3021277640597856710, 17, 2841283189390156382, 2093975922010244338, 2634047237422441254] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_8_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_8.l suffix655 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_8.l ([0, 5, 3599821036108912578] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_8_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_8.r suffix658 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_8.r ([0, 5, 5, 2776717191192516938, 1607069224205818698, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_8_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_8.l suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_8.l ([4609321840723349646] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_8_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_8.r suffix668 = some suffix685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_8.r ([0, 3619390140294149642, 2768820975583418330, 3137830271695046018, 3610687793434464878, 2471882467356596058, 4204734783116083398, 3083941007736063034, 3519151216867154098, 2687022559077079626, 4176851821296088330, 3353668802877126386, 2985037738154525866, 2165787225824511706, 3228047399702413998, 2642834534590227658, 2723679425858733682] ++ tail) = some tail from by
      intro tail
      rfl) suffix685
  | decide +kernel

theorem ok_root_8_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_8.l suffix685 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_8.l ([0, 3743432470244368982, 2061896505610727430, 2754970511872638982, 3805770382229812802, 2038877062327964114, 4607577485948830022, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 13, 1700931291695317454, 1, 3369123527751919226, 0, 1095, 1095, 1095, 13, 1095, 1095, 1095, 1095, 1095, 13, 13, 1095, 1095, 1095, 1095, 1095, 1095, 1, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1913457672843112454, 1, 2272280420018034514, 3511252702964383750, 1984059933286319086, 2091486618338326314, 3334787008380452870] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_8_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_8.r suffix776 = some suffix977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_8.r ([0, 1490691001777156754, 8952499887319442, 2242694854198288390, 0, 1095, 1095, 17, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1364203154836559018, 8609513126104058, 0, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 0, 1095, 1095, 1095, 1095, 1095, 1095, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 647273695133681642, 8407940258621914, 1706001636074713438, 306243297317639754, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 13, 1095, 1095, 13, 13, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 8091247241325482, 0, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 0, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 612487532702885546, 17, 1923035625952718918, 17, 243192467468327538, 9004659135179538, 1837467208126079126, 1562747144816739434, 8707664727246562, 1391610516362055806, 576458425608738298, 8162230794025586, 8416101916158698, 1278784166738149382, 1058344613210031062] ++ tail) = some tail from by
      intro tail
      rfl) suffix977
  | decide +kernel

theorem ok_root_8_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_8.l suffix977 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_8.l ([0, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1, 3852243031401439238, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_8_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_8.r suffix994 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_8.r ([0, 2930793798268186630, 1896012180545253814, 1, 2751097825473769478, 0, 1095, 1095, 1095, 1095, 155, 155, 155, 155, 1095, 155, 1095, 155, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 0, 1095, 1095, 1095, 1095, 155, 155, 155, 155, 155, 1095, 155, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155, 1095, 3452740352403652614, 0, 1095, 2418428608482234494, 1, 2904228339335524358, 155, 155, 3390089351134269446, 2913288006254440590, 1095, 1095, 1095, 2751044834133995526, 155, 155, 155, 155, 1095, 1095, 1, 1, 1095, 1095, 1095, 2625084018440294950, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 2777421614801129478, 1472674862341271966, 1, 2516841018347466758, 0, 1095, 155, 1095, 155, 155, 155, 155, 155, 1095, 1095, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 0, 155, 1095, 155, 155, 155, 155, 155, 155, 1095, 1095, 155, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 155, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 3308405965764759558, 0, 155, 1095, 1095, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1, 1823954118942782134, 1, 2593534739366604806, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1, 2481267897502044558, 1, 1517710069384860262, 2142893889556459526, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1, 2247292234875023438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_8_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_8.l suffix1248 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_8.l ([0, 3472661772710713586, 2793422693439904290, 4273924094283789802, 0, 1095, 1095, 1095, 1095, 1095, 4201865774597699618, 1095, 1095, 1095, 1095, 1095, 3715477525502425466, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 5, 3913662426473568402, 3414474926109759874, 3481291263574341770, 2747793905394145890, 3976686836097357242, 0, 111, 1095, 1095, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 1095, 1095, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 3449783340842883538, 2846986802462464738, 3760513839452903426, 3544464280118106458, 5, 3460675554993247682, 3181030422901430498, 2361279851593210298, 4400025296234263366, 1984362769919025158, 2550342611315464834, 4003708245641271042, 3234559708303988874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_8_3_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l suffix1331 = some suffix1332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l ([1830637170428222394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1332
  | decide +kernel

theorem ok_root_8_3_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r suffix1332 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r ([386269939595484662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_8_3_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l suffix1333 = some suffix1366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l ([0, 1095, 1095, 155, 155, 1095, 1095, 155, 155, 1095, 155, 155, 155, 1095, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix1366
  | decide +kernel

theorem ok_root_8_3_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r suffix1366 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r ([0, 1095, 1095, 155, 155, 1095, 5, 155, 155, 155, 1095, 155, 155, 155, 5, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_8_3_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l suffix1398 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_8_3_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r suffix1399 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_8_3_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l suffix1400 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l ([2712744185491888826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_8_3_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r suffix1401 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r ([1695959365862825062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_8_3_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l suffix1402 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l ([1298861665340628198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_8_3_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r suffix1403 = some suffix1404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r ([7726351835176406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1404
  | decide +kernel

theorem ok_root_8_3_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l suffix1404 = some suffix1437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l ([0, 1095, 155, 155, 155, 1095, 155, 155, 155, 111, 1095, 111, 155, 111, 1095, 111, 111, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155, 111, 1095, 111, 1095, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1437
  | decide +kernel

theorem ok_root_8_3_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r suffix1437 = some suffix1470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r ([0, 155, 1095, 155, 155, 155, 155, 155, 155, 1095, 1095, 155, 155, 155, 1095, 155, 155, 1095, 1095, 155, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1470
  | decide +kernel

theorem ok_root_8_3_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l suffix1470 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l ([2001105886898035782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_8_3_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r suffix1471 = some suffix1472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r ([736632132864056894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1472
  | decide +kernel

theorem ok_root_8_3_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l suffix1472 = some suffix1505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l ([0, 2801897677560749086, 2108998433330175310, 155, 155, 5, 5, 3234014367481600842, 155, 111, 111, 111, 111, 111, 2198811177264356702, 111, 111, 5, 1095, 111, 1095, 5, 5, 3081357735195843330, 2478495226176478222, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1505
  | decide +kernel

theorem ok_root_8_3_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r suffix1505 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r ([0, 155, 5, 155, 155, 5, 5, 155, 155, 754110209923842046, 7435810291449822, 155, 155, 1406832809925942974, 493384765865590782, 155, 155, 1095, 5, 155, 155, 5, 5, 5, 1095, 7857430319619822, 155, 155, 5, 5, 1371251978356661830, 205822137230041086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_8_3_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l suffix1537 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_8_3_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r suffix1538 = some suffix1539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.l T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1539
  | decide +kernel

theorem ok_root_8_3_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l suffix1539 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.l ([1791802004268389134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_8_3_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r suffix1540 = some suffix1541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.l.r T5_8.r.r ([738586833219107418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1541
  | decide +kernel

theorem ok_root_8_3_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l suffix1541 = some suffix1541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1541
  | decide +kernel

theorem ok_root_8_3_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r suffix1541 = some suffix1541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1541
  | decide +kernel

theorem ok_root_8_3_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l suffix1541 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.l ([2389346299611716162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_8_3_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r suffix1542 = some suffix1543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.l.r T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1543
  | decide +kernel

theorem ok_root_8_3_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l suffix1543 = some suffix1544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.l ([862917760777198638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1544
  | decide +kernel

theorem ok_root_8_3_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r suffix1544 = some suffix1545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.l T5_8.r.r ([8187447067122862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1545
  | decide +kernel

theorem ok_root_8_3_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l suffix1545 = some suffix1572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.l ([0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095, 111, 1095, 111, 111, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix1572
  | decide +kernel

theorem ok_root_8_3_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r suffix1572 = some suffix1597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.l.r T5_8.r.r ([0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix1597
  | decide +kernel

theorem ok_root_8_3_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l suffix1597 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.l ([1659465191751949298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_8_3_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r suffix1598 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_8_3_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l suffix1598 = some suffix1618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.l ([0, 5, 1095, 1095, 1095, 5, 5, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1618
  | decide +kernel

theorem ok_root_8_3_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r suffix1618 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.l.r T5_8.r.r ([296531451875171718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_8_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_8.r suffix1330 = some suffix1619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_8.r T4_3.l T5_8.r suffix1331 = some suffix1619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_8_3_8_b13_b0
            · exact ok_root_8_3_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_8_3_8_b13_b2
            · exact ok_root_8_3_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_8_3_8_b13_b4
            · exact ok_root_8_3_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
            · exact ok_root_8_3_8_b13_b6
            · exact ok_root_8_3_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
            · exact ok_root_8_3_8_b13_b8
            · exact ok_root_8_3_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
            · exact ok_root_8_3_8_b13_b10
            · exact ok_root_8_3_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
            · exact ok_root_8_3_8_b13_b12
            · exact ok_root_8_3_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1505)
            · exact ok_root_8_3_8_b13_b14
            · exact ok_root_8_3_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1543)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_8_3_8_b13_b16
            · exact ok_root_8_3_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1540)
            · exact ok_root_8_3_8_b13_b18
            · exact ok_root_8_3_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
            · exact ok_root_8_3_8_b13_b20
            · exact ok_root_8_3_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1542)
            · exact ok_root_8_3_8_b13_b22
            · exact ok_root_8_3_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1544)
            · exact ok_root_8_3_8_b13_b24
            · exact ok_root_8_3_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_8_3_8_b13_b26
            · exact ok_root_8_3_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_8_3_8_b13_b28
            · exact ok_root_8_3_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_8_3_8_b13_b30
            · exact ok_root_8_3_8_b13_b31

theorem ok_root_8_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.r T4_3.r T5_8.l suffix1619 = some suffix1694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_11.r T3_8.r T4_3.r T5_8.l ([0, 4607576803346924110, 0, 1095, 1095, 1095, 4607198210871129594, 1095, 1095, 1095, 155, 1095, 155, 1095, 155, 4607418112769655758, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 4356644996827398150, 4327966856129820170, 4454260816580974234, 4607927796999774990, 4607190406157271510, 0, 1095, 155, 1095, 155, 1095, 155, 1, 155, 111, 111, 1095, 111, 111, 1, 111, 1095, 1095, 1095, 1095, 1095, 1, 1095, 111, 111, 1095, 111, 111, 111, 111, 4212231436832686086, 4111794335569098170, 4210873484651877922, 4589175599873352318, 4607550234570465886, 4249314379160674310, 1, 4068282671619699986, 4465135042726166702, 2731730745815347206, 1, 4454805831061672822, 4428658430522941446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1694
  | decide +kernel

theorem ok_root_8_3_8_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l suffix1695 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 155, 1095, 155, 1095, 155, 1095, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_11
