import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix994 : List ℕ := []
private def suffix962 : List ℕ := [1684353659290586074, 1139418615986482534, 17, 0, 0, 3508882963752452102, 0, 2712646810951295870, 0, 0, 0, 2668746077612306630, 2794732380530102910, 0, 2658419309786145582, 4260412943315772422, 2136116712105387014, 0, 2460736610988880638, 3162796861312472346, 2172594723913471186, 5, 17, 17, 17, 3188574150478273274, 0, 3491044006250018474, 3563383443477764826, 0, 2118278702377736858, 0] ++ suffix994
private def suffix956 : List ℕ := [6327782898804586, 1684354033455696394, 0, 2035634924414798130, 0, 2828979994482558458] ++ suffix962
private def suffix950 : List ℕ := [21, 6793826167899022, 6547788387575178, 139637976616380418, 203809872831408106, 1162298139103593890] ++ suffix956
private def suffix947 : List ℕ := [2776956257160036358, 5941072918513402, 391821387660527754] ++ suffix950
private def suffix938 : List ℕ := [980710632139636742, 7312970840072982, 7225284569564046, 5479389579105554, 0, 0, 7180767409726698, 3128017056532797010, 0] ++ suffix947
private def suffix924 : List ℕ := [1301538241468585574, 0, 0, 0, 21, 637922347050037254, 0, 7620339931681630, 0, 62072777409122310, 2710309354732679186, 0, 0, 53505601730895878] ++ suffix938
private def suffix914 : List ℕ := [1143719459872974354, 1913482877554222802, 17, 0, 0, 7831032999798906, 0, 6669064981248794, 0, 0] ++ suffix924
private def suffix904 : List ℕ := [9, 135106262318848274, 2036920065196837810, 672179853749968214, 0, 0, 2918339545133655730, 17, 9, 9] ++ suffix914
private def suffix885 : List ℕ := [2343534275756329538, 2594079804884978018, 17, 4608676399472649514, 0, 4319777097283004826, 21, 0, 4427045675228686762, 4219879998240958938, 0, 0, 9, 0, 9, 4526168718445546146, 3967678470907726354, 4454146214290725370, 3967678505418434946] ++ suffix904
private def suffix864 : List ℕ := [0, 3719980945224492182, 0, 17, 3886613016697645746, 4111793487448918538, 4436052470999689874, 4264915556629351018, 0, 17, 17, 3850584751998822834, 17, 17, 2918339973649041506, 0, 0, 4192858228736789050, 4030728556562369130, 17, 0] ++ suffix885
private def suffix842 : List ℕ := [0, 3871233270544535558, 0, 2344399516770148358, 0, 1, 3091380879708477186, 2766964162843087702, 3028224983348492290, 3208105463610013170, 3136030114177201978, 0, 3145502793397037578, 9, 9, 0, 3418237347589963678, 17, 0, 0, 3235838359497091938, 3877604847443061650] ++ suffix864
private def suffix837 : List ℕ := [0, 2587030833008085298, 0, 9, 3199968089719869086] ++ suffix842
private def suffix836 : List ℕ := [0] ++ suffix837
private def suffix784 : List ℕ := [0, 3754448410581892074, 4435362282193208926, 9, 0, 5, 3591174764969667630, 5, 9, 3896342267343278030, 3581718767402724574, 3644865661511003574, 3262165615668079838, 3397326157708922230, 3887493268914801758, 3518501581859548286, 3852312556137279318, 2257847123863809602, 0, 3460737235255945930, 9, 9, 9, 9, 9, 3464924038095817586, 3500979043005049982, 9, 9, 9, 9, 9, 9, 9, 9, 3644751647309654786, 21, 9, 9, 9, 9, 9, 3465213965567839462, 0, 9, 9, 9, 9, 9, 9, 4608843584292259374, 3172111352746338834] ++ suffix836
private def suffix783 : List ℕ := [3171803961937450906] ++ suffix784
private def suffix782 : List ℕ := [3396733499468125754] ++ suffix783
private def suffix781 : List ℕ := [3126368564592767094] ++ suffix782
private def suffix780 : List ℕ := [3769521156565870354] ++ suffix781
private def suffix770 : List ℕ := [0, 9, 9, 2325611141661866266, 9, 2686030688174831594, 9, 9, 3090950309237069546, 9] ++ suffix780
private def suffix769 : List ℕ := [1893301758290031422] ++ suffix770
private def suffix602 : List ℕ := [0, 3308161816306380806, 0, 9, 9, 9, 9, 3843438054193268674, 9, 9, 9, 9, 9, 9, 9, 4275265104198813522, 9, 9, 9, 9, 9, 9, 9, 2686453574949291458, 9, 3398276908850983254, 9, 9, 9, 0, 2137312652809723910, 2995, 1885111571507429382, 2999, 1, 3609830900826632350, 2191584399948345350, 3352976480030848050, 2010982993143877638, 2411, 1632584433954836486, 2415, 5, 3424831120355619622, 5, 3307623489401157042, 2722191643974844422, 4608079187141459982, 2713000280456708102, 4238775392764863602, 4275563922791690246, 1, 4041297808722301790, 2739854138726449158, 4607480649030693470, 2712490141488635910, 4202236070163629658, 1, 4419195024944656718, 2812157876568952838, 4022913673658438866, 0, 2391, 3735043353203927834, 2391, 9, 3762434189307303850, 9, 9, 9, 2419, 3725868890742959018, 2415, 3527789792234802222, 3744208478407006378, 3690077364897565370, 3465020692040260066, 9, 4265989392178882642, 3968914183715883738, 3860819374523083242, 9, 4122282792932280122, 9, 9, 9, 4238694883602950514, 3959744110711491450, 3860586097669548738, 3752688556324506630, 4113046697690617914, 3887954565582785162, 3788893197895027082, 9, 0, 1353679027846729734, 2893170209171638458, 9, 1939462457311145990, 9, 9, 799199729144557758, 2838801291913660938, 13, 2595694872965647226, 1795021453117092294, 2965323744189773882, 1542697011466204322, 9, 13, 13, 9, 13, 13, 3581134973973416258, 13, 2793862625098461190, 3536674490433017738, 3226031677850405178, 0, 9, 9, 9, 9, 9, 9, 9, 3235117612445232106, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 9, 9, 9, 9, 3581508090667035554, 9, 9, 9, 9, 9, 9, 9, 3316595976856138566, 3406570825706535050, 2929233786836702810, 9, 3843254698214629382, 3789184138979362618, 13, 9, 9, 4391088737166028934, 3842589411605653650, 3423553190819665346, 3424014113824344498, 3959881287791014222, 3671905341088610218, 3415103989421257994, 9] ++ suffix769
private def suffix594 : List ℕ := [0, 1, 1651101175026593798, 1956711777214689286, 1190951323932028966, 1, 2118911752732143886, 2775637052617756678] ++ suffix602
private def suffix592 : List ℕ := [0, 2703772485109034078] ++ suffix594
private def suffix453 : List ℕ := [0, 2001748877736621426, 3379252133030271970, 0, 13, 13, 3298961490963841310, 13, 13, 2874866662720247074, 13, 2038172571590918150, 3379595275656790358, 13, 3073253743238161970, 13, 3896787953285423726, 0, 3924003064050620898, 5, 13, 5, 4005454223576156218, 9, 9, 9, 4139617293997636458, 3977741737372388702, 3644467341947649374, 3644646824336444926, 3587653660954522518, 3825010290850655154, 3527878762481576722, 9, 4536272495863719874, 4391458233660496434, 4337607812924411134, 13, 4553939216770885802, 4112884734472465266, 4004763730273929890, 9, 2118983203243919114, 2965359718834318090, 1919263515547338722, 3589377351790542590, 2874078886265941998, 0, 1542056261666897998, 2387, 2649163313137539554, 1884812646996385798, 2387, 1425314514041020438, 2415, 1325338027489632702, 2387, 13, 2621446823898942470, 2411, 2411, 1050926406967861534, 2411, 13, 2658728464623812614, 4094299823968985934, 13, 13, 3526327095860225986, 13, 2667159623070564358, 4048744497388127594, 13, 3823564755920939186, 0, 2387, 3950491222146551294, 3617102438857846366, 3644448740444991086, 2387, 3815809397161012302, 2387, 3563722227367005414, 2387, 3914251104146968214, 3580747902929555302, 3635247863935225574, 2387, 3797614506946071782, 2387, 3563554955570859350, 4427047019803118458, 4301350102738791838, 13, 3968338748291526190, 4526565491818228194, 4103675053279726598, 4004473270225865594, 3833626209994763438, 4093780115011906582, 4265101201531080254, 3985693886760955390, 3959129088573640358, 4472196548790479666, 4085466977515187366, 3995175593743199334, 3833441354602515750, 0, 2757491406311099178, 13, 13, 2675973322170338526, 13, 13, 0, 13, 3414910260624256694, 3235012600494214342, 9, 13, 9, 3243303274649481142, 3423745807216234254, 3225776539612327294, 3388011378666204582, 3018734093465636326, 9, 13, 9, 13, 3716136984475397870, 3653157061515963694, 3626416526411640198, 9, 3491683889106010638, 4193967845800699962, 3643420728602747946, 4264995996307991090, 3545114732529036106] ++ suffix592
private def suffix448 : List ℕ := [0, 1632998525054730246, 699548879973425878, 1226768758944169990, 609855117577593774] ++ suffix453
private def suffix447 : List ℕ := [9] ++ suffix448
private def suffix446 : List ℕ := [3390722001245389282] ++ suffix447
private def suffix445 : List ℕ := [2470914318765154310] ++ suffix446
private def suffix442 : List ℕ := [0, 2633246782747025822, 3546975544288618474] ++ suffix445
private def suffix441 : List ℕ := [1660843011968942086] ++ suffix442
private def suffix440 : List ℕ := [0] ++ suffix441
private def suffix439 : List ℕ := [0] ++ suffix440
private def suffix438 : List ℕ := [4375053898722844670] ++ suffix439
private def suffix388 : List ℕ := [0, 4060718443769458694, 0, 4501368357505677786, 4529180916447880850, 0, 4409030240150210546, 0, 4608139451288828162, 4608219112945171830, 21, 4293498666298878842, 21, 4526124293034585010, 4607198353561997174, 4346587211082690558, 4607839489411680994, 0, 4508681991027019102, 21, 4139633223856262630, 4049657825123380814, 21, 3986875539379096726, 21, 4409453068075257326, 4247516892457160270, 4094447522202725966, 4013514550046322302, 4229774949493509262, 21, 3959717473324182790, 3914725405975915894, 4355498417592077734, 21, 21, 4301305516683800078, 21, 4139580258320075990, 4031902301473107470, 4553419048987454466, 4527464862658555902, 0, 3870520614723201530, 21, 3834078203764001562, 21, 3681263568020253218, 21, 3978588477290966494] ++ suffix438
private def suffix387 : List ℕ := [4238528759469666310] ++ suffix388
private def suffix386 : List ℕ := [3940657549151552334] ++ suffix387
private def suffix306 : List ℕ := [0, 1, 4510374784981131270, 3439178562423664646, 0, 1, 4456226894016824150, 9, 4609155063614820590, 21, 4437895492561470602, 4041402511434189146, 4240088428692558830, 9, 21, 4608487393356997794, 21, 3181513786237378566, 4608477051986899758, 0, 1, 3136803270797897734, 1, 3532755470638788614, 1, 1, 2326304803571810310, 3334609484213972998, 2209185039595315206, 2407, 3352992940346413062, 1, 3442968372810084630, 1, 1, 3915082517059616774, 1, 1, 3842830790986813446, 2749054465690320902, 4364716690252427270, 1, 4113257710730670086, 0, 4608767666054288102, 4437419773393889458, 4235461551236051906, 4014187210645088802, 4483106225705185862, 21, 4212811460763039042, 3933386042445367602, 4608345109849503010, 4356134880207305186, 2407, 3986980731718789874, 4302680542354076794, 4248408871266564322, 4167502527907755714, 3924211571394419194, 4608280135977677702, 4608174865733428722, 4275031320539171298, 4608565853560329418, 21, 4607928025876755770, 21, 4607822764256016242, 4238817642358131378, 4608363019946865706, 21, 4581266921151264322, 4131052050998798778, 3501471797159555078, 3906470040747652762, 1, 4608628298173096838, 3878477764926640134, 4607717537515533818, 4284210060788741434] ++ suffix386
private def suffix304 : List ℕ := [0, 2317087124763869190] ++ suffix306
private def suffix303 : List ℕ := [3245091535034916870] ++ suffix304
private def suffix302 : List ℕ := [4427046105530156874] ++ suffix303
private def suffix301 : List ℕ := [3895621879304126678] ++ suffix302
private def suffix300 : List ℕ := [4454067326490747914] ++ suffix301
private def suffix299 : List ℕ := [3634975325754499078] ++ suffix300
private def suffix298 : List ℕ := [17] ++ suffix299
private def suffix297 : List ℕ := [17] ++ suffix298
private def suffix296 : List ℕ := [17] ++ suffix297
private def suffix295 : List ℕ := [17] ++ suffix296
private def suffix294 : List ℕ := [4608122953158902914] ++ suffix295
private def suffix293 : List ℕ := [3518836767813730310] ++ suffix294
private def suffix260 : List ℕ := [0, 2387, 4607629516689181506, 2387, 4382546498124606782, 2395, 4608095176725383658, 2387, 4148930522382584682, 2399, 4607294998724095150, 2387, 4301261527628803606, 2399, 4553787857829620546, 2407, 4103683222308064318, 4607252080436602354, 4607427507423783522, 4553147603731417290, 4607374949447355502, 4607805654074549402, 21, 4607691609207859010, 4463743086784228114, 4282930883601598426, 4544139386133924730, 4192859118246775306, 4499103587059395886, 4607409554897659506, 4607541246379420298, 4607295514355321058, 4409497374958054378] ++ suffix293
private def suffix227 : List ℕ := [0, 2100826692009230342, 2387, 1902554470397100038, 2387, 2236198125090234374, 2619, 2101055278264107014, 2387, 2001404401341767686, 2399, 1739976266189930614, 2387, 2181926102470574086, 2399, 1992678513268236294, 2407, 2631732766095286278, 3797105766949371910, 2622471021350395910, 3814900726444073654, 1, 3644690687173476358, 2667955012279345158, 4139528896941056006, 2667295396188905478, 3832571373396378102, 2639847849471942662, 3688456459636032762, 2703798670643896326, 4013224951638933510, 2694563185245380614, 4282931386633462214] ++ suffix260
private def suffix205 : List ℕ := [0, 4139773629362126854, 21, 4607655975697195494, 4607717151797807274, 4005276401567649798, 4608354465650708654, 21, 4607250445414461782, 4607443880599308298, 4508110169781634306, 4607365050203015778, 4608023788099735622, 21, 4607874708987630446, 4607865937577625906, 4607366095234417430, 21, 17, 4363995419674690946, 21, 4607514799342797830] ++ suffix227
private def suffix181 : List ℕ := [0, 1, 2821146952675450886, 2217990315990695942, 2911034588004491270, 1, 1, 2956457122271477766, 2262841242283311110, 2946807757395296262, 2163674347324325894, 3081542324579672070, 1, 2983267150202904582, 2290073825668898822, 3109174648889147398, 1, 3441857232342401030, 1, 17, 2676557274044121094, 3742815563855216646, 1, 3617444239608963078] ++ suffix205
private def suffix156 : List ℕ := [0, 3625406339905345922, 4075765777432042726, 3422937895944592354, 5, 4111794893017020410, 4517118273993600142, 3958672797055974242, 4436053729288650494, 17, 17, 17, 17, 3769520676907846090, 4210873082763005214, 3661434560208456774, 4147822919488376582, 4156830777462507410, 4427046358957083458, 4075766181276670458, 4391017741940620582, 17, 17, 17, 17] ++ suffix181
private def suffix134 : List ℕ := [0, 1947124428660675278, 2684734715998655642, 2549758667884902290, 1974392110871552198, 2973009072716665118, 1785091882566455774, 2747987420082836858, 17, 17, 17, 1911016106027893262, 2945362608599892910, 1694641486220608342, 2765218957782308690, 2613243954624471046, 3616548829719835166, 13, 17, 17, 13, 17] ++ suffix156
private def suffix112 : List ℕ := [0, 3796542534236156774, 4165837276998412378, 3715478058141472394, 4120801542230817458, 4391017302722256902, 4607251200404612906, 4255909729660986418, 4598182780073257458, 17, 17, 17, 17, 3958671205294203954, 4318958933564786954, 3868599564329723674, 4264916029615647530, 4237895339322221826, 21, 17, 17, 17] ++ suffix134
private def suffix111 : List ℕ := [3431750908283441846] ++ suffix112
private def suffix86 : List ℕ := [0, 4608550114276766078, 4608320581464631434, 4239237446359422546, 4545213269153782642, 4609085781986820166, 21, 4608927889463362626, 4239447190073510338, 4608035147597767526, 4607981644011776458, 4571830917408806842, 4472873882311961678, 4608663178613006838, 4608398908322998410, 4608496502906611138, 4203189454118062730, 4608409023423243466, 4607683372571255866, 21, 4607569349137373010, 4607674240023612282, 4608175360656417542, 4608070116144145882, 4518015204069313082] ++ suffix111
private def suffix63 : List ℕ := [0, 1, 2911536682141933574, 2146215077086650374, 3073508832103444566, 1, 1, 3118913404721266694, 2182111438957223942, 2947248768419446790, 2037943933926375430, 3100073033173291182, 1, 2983646369469997062, 2191303286993289222, 3407328953153503238, 1, 3536578582549102598, 13, 3671418857040454086, 1, 1, 3815942564781907974] ++ suffix86
private def suffix51 : List ℕ := [0, 21, 3978414658248294406, 21, 21, 21, 4383149204866662406, 21, 21, 4176598566290759686, 21, 21] ++ suffix63
private def suffix44 : List ℕ := [0, 1, 1, 1, 2830330537445359622, 1, 1] ++ suffix51
private def suffix43 : List ℕ := [3824914588403504914] ++ suffix44
private def suffix42 : List ℕ := [2532997644574543878] ++ suffix43
private def suffix41 : List ℕ := [4446045966029557838] ++ suffix42
private def suffix40 : List ℕ := [2731154864252026886] ++ suffix41
private def suffix39 : List ℕ := [0] ++ suffix40
private def suffix30 : List ℕ := [0, 2209053837834665990, 1785847994144497670, 2128279443676864518, 2145229301268521182, 1640817900960539014, 2334811175753515014, 1983469338814275590, 2811335885510418438] ++ suffix39
private def suffix21 : List ℕ := [0, 2758193530216751110, 3527825187050602558, 1, 21, 2784423265020354950, 3643796923315167974, 2974005131125112838, 4328642454806503430] ++ suffix30
private def suffix20 : List ℕ := [2758105362952380422] ++ suffix21
private def suffix17 : List ℕ := [0, 1, 4222699532038980326] ++ suffix20
private def suffix8 : List ℕ := [0, 2695803417524097030, 3645860873462878358, 2542981003459252230, 5, 1, 3862279476869349382, 2831210794376929286, 4610098079474487750] ++ suffix17
private def suffix7 : List ℕ := [2407995218761097222] ++ suffix8
private def suffix6 : List ℕ := [0] ++ suffix7
private def suffix5 : List ℕ := [0] ++ suffix6
private def suffix4 : List ℕ := [0] ++ suffix5
private def suffix2 : List ℕ := [0, 0] ++ suffix4
private def suffix1 : List ℕ := [2107691706025102306] ++ suffix2
private def suffix0 : List ℕ := [1] ++ suffix1

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_5.v).add v.v) T1_10 T2_5 v L4 L5

private noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add v.v) T1_10 T2_5 T3_0 v L5

private theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by decide +kernel

private theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix1 := by decide +kernel

private theorem ok_root_0_2 : run_root_0 T4_2 suffix1 = some suffix2 := by decide +kernel

private theorem ok_root_0_3 : run_root_0 T4_3 suffix2 = some suffix2 := by decide +kernel

private theorem ok_root_0_4 : run_root_0 T4_4 suffix2 = some suffix2 := by decide +kernel

private theorem ok_root_0_5 : run_root_0 T4_5 suffix2 = some suffix2 := by decide +kernel

private theorem ok_root_0_6 : run_root_0 T4_6 suffix2 = some suffix2 := by decide +kernel

private theorem ok_root_0_7 : run_root_0 T4_7 suffix2 = some suffix4 := by decide +kernel

private noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_8.v).add v.v) T1_10 T2_5 T3_0 T4_8 v

private theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix4 = some suffix4 := by decide +kernel

private theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix4 = some suffix4 := by decide +kernel

private theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix4 = some suffix4 := by decide +kernel

private theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix4 = some suffix4 := by decide +kernel

private theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix4 = some suffix4 := by decide +kernel

private theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix4 = some suffix4 := by decide +kernel

private theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix4 = some suffix4 := by decide +kernel

private theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix4 = some suffix5 := by decide +kernel

private theorem ok_root_0_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_8.l T5_8.l suffix6 = some suffix6 := by decide +kernel

private theorem ok_root_0_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_8.l T5_8.r suffix6 = some suffix7 := by decide +kernel

private theorem ok_root_0_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_8.r T5_8.l suffix7 = some suffix8 := by decide +kernel

private theorem ok_root_0_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_8.r T5_8.r suffix8 = some suffix17 := by decide +kernel

private theorem ok_root_0_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_8.l T5_8.l suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_0_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_8.l T5_8.r suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_0_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_8.r T5_8.l suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_0_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_8.r T5_8.r suffix17 = some suffix20 := by decide +kernel

private theorem ok_root_0_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_8.l T5_8.l suffix20 = some suffix21 := by decide +kernel

private theorem ok_root_0_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_8.l T5_8.r suffix21 = some suffix30 := by decide +kernel

private theorem ok_root_0_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_8.r T5_8.l suffix30 = some suffix39 := by decide +kernel

private theorem ok_root_0_8_8_b11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix40 = some suffix41 := by decide +kernel

private theorem ok_root_0_8_8_b11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix41 = some suffix42 := by decide +kernel

private theorem ok_root_0_8_8_b11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix42 = some suffix43 := by decide +kernel

private theorem ok_root_0_8_8_b11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix43 = some suffix44 := by decide +kernel

private theorem ok_root_0_8_8_b11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix44 = some suffix51 := by decide +kernel

private theorem ok_root_0_8_8_b11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix51 = some suffix63 := by decide +kernel

private theorem ok_root_0_8_8_b11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix63 = some suffix86 := by decide +kernel

private theorem ok_root_0_8_8_b11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix86 = some suffix111 := by decide +kernel

private theorem ok_root_0_8_8_b11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix111 = some suffix112 := by decide +kernel

private theorem ok_root_0_8_8_b11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix112 = some suffix134 := by decide +kernel

private theorem ok_root_0_8_8_b11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix134 = some suffix156 := by decide +kernel

private theorem ok_root_0_8_8_b11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix156 = some suffix181 := by decide +kernel

private theorem ok_root_0_8_8_b11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix181 = some suffix205 := by decide +kernel

private theorem ok_root_0_8_8_b11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix205 = some suffix227 := by decide +kernel

private theorem ok_root_0_8_8_b11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix227 = some suffix260 := by decide +kernel

private theorem ok_root_0_8_8_b11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix260 = some suffix293 := by decide +kernel

private theorem ok_root_0_8_8_b11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix293 = some suffix293 := by decide +kernel

private theorem ok_root_0_8_8_b11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix293 = some suffix293 := by decide +kernel

private theorem ok_root_0_8_8_b11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix293 = some suffix293 := by decide +kernel

private theorem ok_root_0_8_8_b11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix293 = some suffix293 := by decide +kernel

private theorem ok_root_0_8_8_b11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix293 = some suffix293 := by decide +kernel

private theorem ok_root_0_8_8_b11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix293 = some suffix293 := by decide +kernel

private theorem ok_root_0_8_8_b11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix293 = some suffix294 := by decide +kernel

private theorem ok_root_0_8_8_b11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix294 = some suffix295 := by decide +kernel

private theorem ok_root_0_8_8_b11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix295 = some suffix296 := by decide +kernel

private theorem ok_root_0_8_8_b11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix296 = some suffix297 := by decide +kernel

private theorem ok_root_0_8_8_b11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix297 = some suffix298 := by decide +kernel

private theorem ok_root_0_8_8_b11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix298 = some suffix299 := by decide +kernel

private theorem ok_root_0_8_8_b11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix299 = some suffix300 := by decide +kernel

private theorem ok_root_0_8_8_b11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix300 = some suffix301 := by decide +kernel

private theorem ok_root_0_8_8_b11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix301 = some suffix302 := by decide +kernel

private theorem ok_root_0_8_8_b11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix302 = some suffix303 := by decide +kernel

private theorem ok_root_0_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_8.r T5_8.r suffix39 = some suffix303 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.l T2_5.r T3_0.l T4_8.r T5_8.r suffix40 = some suffix303
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix44)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix41)
            · exact ok_root_0_8_8_b11_b0
            · exact ok_root_0_8_8_b11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix43)
            · exact ok_root_0_8_8_b11_b2
            · exact ok_root_0_8_8_b11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix63)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix51)
            · exact ok_root_0_8_8_b11_b4
            · exact ok_root_0_8_8_b11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix86)
            · exact ok_root_0_8_8_b11_b6
            · exact ok_root_0_8_8_b11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix134)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix112)
            · exact ok_root_0_8_8_b11_b8
            · exact ok_root_0_8_8_b11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix156)
            · exact ok_root_0_8_8_b11_b10
            · exact ok_root_0_8_8_b11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix227)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix205)
            · exact ok_root_0_8_8_b11_b12
            · exact ok_root_0_8_8_b11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix260)
            · exact ok_root_0_8_8_b11_b14
            · exact ok_root_0_8_8_b11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix295)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
            · exact ok_root_0_8_8_b11_b16
            · exact ok_root_0_8_8_b11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
            · exact ok_root_0_8_8_b11_b18
            · exact ok_root_0_8_8_b11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
            · exact ok_root_0_8_8_b11_b20
            · exact ok_root_0_8_8_b11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix294)
            · exact ok_root_0_8_8_b11_b22
            · exact ok_root_0_8_8_b11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix299)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix297)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
            · exact ok_root_0_8_8_b11_b24
            · exact ok_root_0_8_8_b11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
            · exact ok_root_0_8_8_b11_b26
            · exact ok_root_0_8_8_b11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix301)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix300)
            · exact ok_root_0_8_8_b11_b28
            · exact ok_root_0_8_8_b11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
            · exact ok_root_0_8_8_b11_b30
            · exact ok_root_0_8_8_b11_b31

private theorem ok_root_0_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_8.l T5_8.l suffix303 = some suffix303 := by decide +kernel

private theorem ok_root_0_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_8.l T5_8.r suffix303 = some suffix304 := by decide +kernel

private theorem ok_root_0_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_8.r T5_8.l suffix304 = some suffix306 := by decide +kernel

private theorem ok_root_0_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_8.r T5_8.r suffix306 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_8.l T5_8.l suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_8.l T5_8.r suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_8.r T5_8.l suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_8.r T5_8.r suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_8.l T5_8.l suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_8.l T5_8.r suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_8.r T5_8.l suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_8.r T5_8.r suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_8.l T5_8.l suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_8.l T5_8.r suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_8.r T5_8.l suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_0_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_8.r T5_8.r suffix386 = some suffix387 := by decide +kernel

private theorem ok_root_0_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_8.l T5_8.l suffix387 = some suffix387 := by decide +kernel

private theorem ok_root_0_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_8.l T5_8.r suffix387 = some suffix387 := by decide +kernel

private theorem ok_root_0_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_8.r T5_8.l suffix387 = some suffix387 := by decide +kernel

private theorem ok_root_0_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_8.r T5_8.r suffix387 = some suffix388 := by decide +kernel

private theorem ok_root_0_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_8.v).add T5_8.v) T1_10 T2_5 T3_0 T4_8 T5_8 suffix5 = some suffix388 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_5 T3_0 T4_8 T5_8 suffix6 = some suffix388
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6)
            · exact ok_root_0_8_8_b0
            · exact ok_root_0_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix8)
            · exact ok_root_0_8_8_b2
            · exact ok_root_0_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
            · exact ok_root_0_8_8_b4
            · exact ok_root_0_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
            · exact ok_root_0_8_8_b6
            · exact ok_root_0_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix30)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix21)
            · exact ok_root_0_8_8_b8
            · exact ok_root_0_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix39)
            · exact ok_root_0_8_8_b10
            · exact ok_root_0_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix304)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
            · exact ok_root_0_8_8_b12
            · exact ok_root_0_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
            · exact ok_root_0_8_8_b14
            · exact ok_root_0_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b16
            · exact ok_root_0_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b18
            · exact ok_root_0_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b20
            · exact ok_root_0_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b22
            · exact ok_root_0_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b24
            · exact ok_root_0_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b26
            · exact ok_root_0_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
            · exact ok_root_0_8_8_b28
            · exact ok_root_0_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
            · exact ok_root_0_8_8_b30
            · exact ok_root_0_8_8_b31

private theorem ok_root_0_8_9 : run_root_0_8 T5_9 suffix388 = some suffix438 := by decide +kernel

private theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix438 = some suffix439 := by decide +kernel

private theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_8 : run_root_0 T4_8 suffix4 = some suffix439 := by
  have h12 : allH [] run_root_0_8 suffix439 = some suffix439 := rfl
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

private noncomputable def run_root_0_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_9.v).add v.v) T1_10 T2_5 T3_0 T4_9 v

private theorem ok_root_0_9_0 : run_root_0_9 T5_0 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_9_1 : run_root_0_9 T5_1 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_9_2 : run_root_0_9 T5_2 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_9_3 : run_root_0_9 T5_3 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_9_4 : run_root_0_9 T5_4 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_9_5 : run_root_0_9 T5_5 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_9_6 : run_root_0_9 T5_6 suffix439 = some suffix439 := by decide +kernel

private theorem ok_root_0_9_7 : run_root_0_9 T5_7 suffix439 = some suffix440 := by decide +kernel

private theorem ok_root_0_9_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_9.l T5_8.l suffix441 = some suffix442 := by decide +kernel

private theorem ok_root_0_9_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_9.l T5_8.r suffix442 = some suffix445 := by decide +kernel

private theorem ok_root_0_9_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_9.r T5_8.l suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_0_9_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_9.r T5_8.r suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_0_9_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_9.l T5_8.l suffix445 = some suffix446 := by decide +kernel

private theorem ok_root_0_9_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_9.l T5_8.r suffix446 = some suffix447 := by decide +kernel

private theorem ok_root_0_9_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_9.r T5_8.l suffix447 = some suffix447 := by decide +kernel

private theorem ok_root_0_9_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_9.r T5_8.r suffix447 = some suffix448 := by decide +kernel

private theorem ok_root_0_9_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_9.l T5_8.l suffix448 = some suffix453 := by decide +kernel

private theorem ok_root_0_9_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_9.l T5_8.r suffix453 = some suffix592 := by decide +kernel

private theorem ok_root_0_9_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_9.r T5_8.l suffix592 = some suffix592 := by decide +kernel

private theorem ok_root_0_9_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_9.r T5_8.r suffix592 = some suffix594 := by decide +kernel

private theorem ok_root_0_9_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_9.l T5_8.l suffix594 = some suffix602 := by decide +kernel

private theorem ok_root_0_9_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_9.l T5_8.r suffix602 = some suffix769 := by decide +kernel

private theorem ok_root_0_9_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_9.r T5_8.l suffix769 = some suffix770 := by decide +kernel

private theorem ok_root_0_9_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_9.r T5_8.r suffix770 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_9.l T5_8.l suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_9.l T5_8.r suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_9.r T5_8.l suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_9.r T5_8.r suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_9.l T5_8.l suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_9.l T5_8.r suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_9.r T5_8.l suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_9.r T5_8.r suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_9.l T5_8.l suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_0_9_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_9.l T5_8.r suffix780 = some suffix781 := by decide +kernel

private theorem ok_root_0_9_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_9.r T5_8.l suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_0_9_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_9.r T5_8.r suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_0_9_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_9.l T5_8.l suffix781 = some suffix782 := by decide +kernel

private theorem ok_root_0_9_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_9.l T5_8.r suffix782 = some suffix783 := by decide +kernel

private theorem ok_root_0_9_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_9.r T5_8.l suffix783 = some suffix783 := by decide +kernel

private theorem ok_root_0_9_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_9.r T5_8.r suffix783 = some suffix784 := by decide +kernel

private theorem ok_root_0_9_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_9.v).add T5_8.v) T1_10 T2_5 T3_0 T4_9 T5_8 suffix440 = some suffix784 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_5 T3_0 T4_9 T5_8 suffix441 = some suffix784
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix448)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix442)
            · exact ok_root_0_9_8_b0
            · exact ok_root_0_9_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
            · exact ok_root_0_9_8_b2
            · exact ok_root_0_9_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix447)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix446)
            · exact ok_root_0_9_8_b4
            · exact ok_root_0_9_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix447)
            · exact ok_root_0_9_8_b6
            · exact ok_root_0_9_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix594)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix453)
            · exact ok_root_0_9_8_b8
            · exact ok_root_0_9_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
            · exact ok_root_0_9_8_b10
            · exact ok_root_0_9_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
            · exact ok_root_0_9_8_b12
            · exact ok_root_0_9_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix770)
            · exact ok_root_0_9_8_b14
            · exact ok_root_0_9_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b16
            · exact ok_root_0_9_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b18
            · exact ok_root_0_9_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b20
            · exact ok_root_0_9_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b22
            · exact ok_root_0_9_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_9_8_b24
            · exact ok_root_0_9_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
            · exact ok_root_0_9_8_b26
            · exact ok_root_0_9_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix783)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix782)
            · exact ok_root_0_9_8_b28
            · exact ok_root_0_9_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix783)
            · exact ok_root_0_9_8_b30
            · exact ok_root_0_9_8_b31

private theorem ok_root_0_9_9 : run_root_0_9 T5_9 suffix784 = some suffix836 := by decide +kernel

private theorem ok_root_0_9_10 : run_root_0_9 T5_10 suffix836 = some suffix837 := by decide +kernel

private theorem ok_root_0_9_11 : run_root_0_9 T5_11 suffix837 = some suffix837 := by decide +kernel

private theorem ok_root_0_9 : run_root_0 T4_9 suffix439 = some suffix837 := by
  have h12 : allH [] run_root_0_9 suffix837 = some suffix837 := rfl
  have h11 := prepend (f := run_root_0_9) ok_root_0_9_11 h12
  have h10 := prepend (f := run_root_0_9) ok_root_0_9_10 h11
  have h9 := prepend (f := run_root_0_9) ok_root_0_9_9 h10
  have h8 := prepend (f := run_root_0_9) ok_root_0_9_8 h9
  have h7 := prepend (f := run_root_0_9) ok_root_0_9_7 h8
  have h6 := prepend (f := run_root_0_9) ok_root_0_9_6 h7
  have h5 := prepend (f := run_root_0_9) ok_root_0_9_5 h6
  have h4 := prepend (f := run_root_0_9) ok_root_0_9_4 h5
  have h3 := prepend (f := run_root_0_9) ok_root_0_9_3 h4
  have h2 := prepend (f := run_root_0_9) ok_root_0_9_2 h3
  have h1 := prepend (f := run_root_0_9) ok_root_0_9_1 h2
  have h0 := prepend (f := run_root_0_9) ok_root_0_9_0 h1
  exact h0

private theorem ok_root_0_10 : run_root_0 T4_10 suffix837 = some suffix842 := by decide +kernel

private theorem ok_root_0_11 : run_root_0 T4_11 suffix842 = some suffix842 := by decide +kernel

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix842 := by
  have h12 : allH [] run_root_0 suffix842 = some suffix842 := rfl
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

private theorem ok_root_1 : run_root T3_1 suffix842 = some suffix864 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix864 = some suffix885 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix885 = some suffix904 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix904 = some suffix914 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix914 = some suffix924 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix924 = some suffix938 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix938 = some suffix947 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix947 = some suffix950 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix950 = some suffix956 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix956 = some suffix962 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix962 = some suffix994 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_10.v).add T2_5.v) T1_10 T2_5 L3 L4 L5 suffix0 = some suffix994 := by
  have h12 : allH [] run_root suffix994 = some suffix994 := rfl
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
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_10 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab10_05
