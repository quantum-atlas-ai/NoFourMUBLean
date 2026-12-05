import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_11.v).add v.v) T1_9 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2344792116264545654, 1191721430624186366, 2560639442576403686, 13, 1876101095326166558, 13, 1116386938692635562] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 13, 13, 0, 0, 3425682415720323282, 3353747966817453890, 2921996139077818586, 0, 3326999047757047106, 17, 3066273037858660358, 0, 0, 17, 17, 8335494407350850, 8133330414062178] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix26 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2812712286166928130, 0, 0, 0, 5585276028210662, 103591276442250454, 6019909396917390, 0, 1180074869352009726, 0, 292786740897648638, 0, 0, 0, 1756410565949893670, 13, 0, 0, 3425585658563528474, 3484281987267552506, 3709844598699786502, 0, 0, 3461737601169356794, 3407896715638425002, 3272789088003955090, 3147167324680402738, 3601349189844362890, 3574661843506676486, 3416702172224559250, 3520983694989399162, 3173568797350987346, 2768570286614144906, 3299775140218307674, 3074815061577287042, 0, 3466782160283853462, 2913675035062903598, 1, 3201545355684216838, 2552832910946215130, 3039300836009246966, 2858662648233836550, 0, 2156368066114492834, 2534323178285570122, 2183450537356236866, 0, 1454659813556131658, 2076156760359899998, 1823674675476250630, 1165656944485079258, 1463666511386330078, 0, 2093750699592773638, 7967123702613906, 1795532065802820074, 1291661148331973122, 1687314166655752946, 1115656261304589318, 0, 1804188599957659094, 6733243576569198] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix89 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2846283705550671422, 2776068230787403078, 0, 0, 2316323163380531198, 3082120050132393614, 0, 789194258235158310, 707073883360799862, 1973016437579352818, 1623612536859749590, 555626608987422070, 1393318696846608458, 0, 2234277734934499326, 3269779816308195326, 0, 17, 1882513146097191578, 17, 17, 689560912992251662, 2233819703494963198, 1261016131375311578, 17, 1095254314926272046, 2495195907722850302, 1351088492878940794, 2540037888735546162, 2954368753688243246, 3072483414446059166, 3788045650739453950, 0, 1496342962230242694, 2828603317696983038, 1612534954320341450, 2774225373940681466, 3116499288773462730, 3481290210108918918, 2424954048749677918, 0, 772362006046412502, 5356593528110902, 1855965389761122302, 1245380575559544206, 2082733107598569374, 555327894011805166, 2072437586162388990, 1164667278095731886, 1930129165770772054, 0, 3369288552500310014, 2857387384928865374, 3235417143463349598, 0, 9, 2308036260039200342, 1244835716008766518, 2370101969145499382, 9, 1722489732055214906, 2622752054533016886, 9, 2146390029073771814, 9, 3590506562547568110, 3315369445737811326, 0, 0, 1630310931679357106, 455390534723172986, 1892887757751990122, 0, 0, 17, 17, 0, 1972584872810432122, 17, 17, 3188555797082638770, 0, 806152371426318986, 17, 743102517196913154, 2769720403586866366, 17, 17, 348707041855528102, 1766776948109783038, 698690227601930402, 2161734480571972298, 0, 17, 2603087227226487018, 0, 1085842495939000562, 2558052436864854738, 1702368817867846938, 17, 1559265814076758010, 2990398601553136242, 1918542106418926310, 3810052866357663298, 2171692222699797086, 2954794580324228546, 987435457962833762, 2440958232005048858, 9, 3225591752940374678, 1352746288529012258, 2927919385110272146, 0, 3571361421635144690, 17, 3985692990543064026, 17, 3518843607603408894, 3931648352317598758, 3483237495177088574, 4607303160021781442, 0, 3071462198409204486, 3837072867404908570, 3062455135283669938, 0, 3958670619852909718, 0, 3363019237884780550, 3763382019388652114, 0, 3466610714692944470, 0, 1, 0, 0, 2777420277892740618, 0, 2750773801960411142, 2471760847044812806, 0, 2570257041061699590, 7977091944723134, 5, 0, 1598776920727748934, 1777579213813979954, 6442174306217110, 2018285012415225854, 2191374568172559798, 123597765725097982, 420703898236739582] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix241 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3000887095600754462, 2955552449236729854, 0, 4040036260861660098, 4165837674823929070, 3190565736294738666, 3563942361620491366, 3433074123996195902, 0, 0, 0, 3796542411759724194, 3652426816072509706, 0, 3459221863419554250, 3359693445968585754, 9, 3082154332178540402, 0, 4580168643132820458, 3931649830247286466, 9, 4608148151153388090, 4607480344595779742, 4607404804903269742, 4221212966548064666, 4608016682930578514, 3877606997379976222, 17, 0, 4544139197549047022, 3949663609937807674, 21, 3895621065948294158, 0, 0, 2695355669211144198, 0, 0, 2821499388501737478, 1, 2902793818643300358, 0, 1721901029478586450, 0, 6775949217025310, 1114107667746357246, 1316655585646870526] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix289 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4608751069821199890, 4553146958958856522, 0, 4472082175544042414, 4229749388477947910, 0, 2937428873587450590, 2603493997476202266, 0, 3261814972604702726, 3306697654178603542, 0, 2225877199275166290, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix304 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([4608175098562594034, 4607313635631433066, 0, 0, 4030729585432388126, 0, 0, 0, 3517318811308721506, 3589376585810895798, 4111794370504073494, 3242599182550082930, 3697462710864896966, 17, 4075765182186357414, 3643419145583805738, 0, 0, 17, 3386713761067681314, 0, 3234182663935943962, 3008413111991920794, 3359693505871226442, 3242600214719039610, 2612095666153851522] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_11.v).add T3_7.v).add v.v) T1_9 T2_11 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix330 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix330 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix330 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix330 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix330 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0, 0, 4508111471893332870] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix333 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([0, 17, 3440757763399730690, 17, 4075765958148417730, 3179549229179193690, 0, 3814556524128405010, 3499304232485750578, 4228887663970687362, 4580314749548512930, 0, 4229010724478042198, 4607726534923973094, 4183851428140826926, 4607541636355732158, 0, 17, 17, 17, 4246901651133043730, 17, 4021721420648187178, 17, 3562354739634750062, 3386714173720044430, 3368700118581322694, 3904628440104690422, 17, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 17, 17, 17, 3814556223908922378, 3553347196438644010, 0, 4237991045827257062, 4102856411029128198, 4607664318220489818, 4598480870889166154, 4030799358157291910, 4391474064381755750, 3868625541998838470, 4238324970944619206, 4607409678325486174, 4608271205404070838, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 4608130064390165690, 3949664032735765094, 21, 3760512616424514478, 4274080943051260718, 4598182370385818422, 4608059910059119682, 4282930027144856754, 4607892363611469130, 4607718703021275210, 4086527471288064010, 0, 4607866825374439058, 4607602642238060410, 3823564165731022170, 4607674054063699354, 2603089060068175418, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 3646097768398723986, 3298679147399749366, 3452521831414635822, 4607541781356713778, 17, 3756009619421613726, 3583257817391751062, 0, 4338454934052673650, 4347577220827453162, 4177038113853413306, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 4195025737679378602, 3637336387667106578, 3547369613220125758, 5, 4608565890395650010, 4555225901205297258, 4608327923739687194, 4609189408128653714, 3916805639577279782, 3853886696546377406, 3817932392031591766, 3949664452036331042, 4598182931588367538, 0, 17, 17, 0, 4517117327624676466, 4174843412431234498, 4607742580729382426, 4607779715931245194, 4608619438131640818, 4246902043066297306, 0, 4608600773499713906, 4608296784682039962, 4609145100860594866, 0, 4608328285401765146, 3672925260681845138, 4608024149528626882, 4609734704348994670] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix536 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([0, 2540037751808256498, 0, 0, 17, 17, 17, 0, 879, 879, 879, 987, 879, 879, 987, 879, 879, 879, 987, 3161533711306663578, 17, 0, 4391323714756155026, 3706469300838171658, 4094200617408668722, 3535332240095143242, 3950093838878909834, 0, 879, 4274529122888246378, 879, 879, 4319529840300414306, 879, 879, 879, 987, 879, 879, 879, 879, 17, 879, 4607971082107549082, 879, 879, 987, 987, 879, 879, 879, 879, 4608015182823093778, 3805741379629549282, 4418872240583096226, 17, 4120958186353591450, 4021720853645739554, 4607742263320999586, 3796540502952167274, 4517599296606967850, 3224582869315373698, 0, 2229302652285890558, 0, 4598735476550522354, 879, 879, 987, 987, 4310857346973702506, 879, 2297643347638779902, 879, 879, 987, 879, 4518800296972917658, 3472281724791904866, 3191435717276344182, 3170624479610564606, 3155318580834033662, 0, 4293251623091706274, 4213039586592430578, 4275029756598033322, 4276106856528616322, 3452951878264954318, 3583670342058515686, 3345040769168711606, 4608085335749270242, 4609153532485016346, 4607767762054913294, 4537077564812074142, 3628758903485079550, 3836130877151125222, 3144770569552617470, 17, 0, 17, 0, 0, 4607961807717317686, 4609047618264833054, 0, 4608396683335031018, 3736203061425609734, 3853278088151510438] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix644 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix645 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix645 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix645 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix645 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix330 = some suffix645 := by
  have h12 : allH [] run_root_7 suffix645 = some suffix645 := rfl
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

theorem ok_root_8 : run_root T3_8 suffix645 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2846283705550671422, 2981690314539053054, 3171752005715897614, 3869497514856693462, 3573398819661945794, 3153346103757516494, 0, 3055625341391265206, 0, 3146400785156611646, 3200742610457074990, 2938988336168684718, 3074544650855558510, 0, 2792240389973216438, 0, 0, 2651066055317209086, 3011911856387268398, 2921703042717167294, 0, 0, 0, 2452468237917494558, 0, 2812009187737870310] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix671 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2865717985100205454, 2666490678743265278, 2965078548800211762, 2982784938025143374, 2972752899444682214, 0, 0, 0, 0, 2305850493087493190, 2135567456080125950, 2344328976207453326, 0, 4607507699910669722, 4608628848362527170, 4455946789133411362, 3618927181483616386, 0, 3517319175512287466, 4309953267586087858, 3323664297079282490, 4085257439850694682, 3152527845618125458, 4032344266491149018, 3796789569144601942, 0, 2918340845315702150, 1811858313131450366, 2200504346125278750, 0, 0, 3501763162297670562, 3699068952220016110, 0, 0, 2308547151254265510, 1921184279019151358, 2686286595208543806, 2109209670287904766] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add v.v) T1_9 T2_11 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix710 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([2613243370602294686] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix711 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([2910920742069971690, 2810658565951278262, 2612095223286013102] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix714 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([9, 0, 2837275324998088946] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix717 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([3046582300636935866, 3108639056116838654, 2819260859819807446] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix720 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([2426548037783535614, 0, 0, 3262421005576503302, 3508311856687939766, 2974436585148014598, 2873831443639267334, 3145011232154550278, 2541871436154589190, 3008411374716645886, 5, 0, 2720181470682957618, 2170742015706380050, 2567059731322729634, 1441651894891050098, 2044641354142693042, 0, 338648600484876286, 1096893366882278998, 2083497743220743270] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

noncomputable def run_root_10_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_5.v).add v.v) T1_9 T2_11 T3_10 T4_5 v

theorem ok_root_10_5_0 : run_root_10_5 T5_0 suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_10_5_1 : run_root_10_5 T5_1 suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_10_5_2 : run_root_10_5 T5_2 suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_10_5_3 : run_root_10_5 T5_3 suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_10_5_4 : run_root_10_5 T5_4 suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_10_5_5 : run_root_10_5 T5_5 suffix741 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_10_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_6.l suffix743 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_6.l ([0, 3700685797799501830] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_10_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_6.r suffix745 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_6.r ([0, 4607718944219656742, 17, 0, 611, 611, 0, 17, 3814908947052108186, 17, 611, 611, 611, 611, 3734151351432314886, 3566857680233600558, 0, 4607751439302612498, 4608103025232918298, 4607592641754166562, 4608537989477262738, 779, 611, 611, 611, 611, 611, 4608722908954686602, 611, 611, 0, 611, 17, 4607518145381984326, 17, 4192857066541680254, 17, 779, 1936554002365852990, 611, 611, 611, 611, 611, 611, 611, 611, 4607451680843286542, 17, 611, 611, 611, 611, 611, 611, 611, 611, 4446965893721907206, 4409543002663154542, 4609491260926734750, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 4220614425125581178, 3679449226257506350, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 4607263024065071190, 3368700117387117510, 3952439273838358534, 0, 611, 611, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_10_5_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_6.l suffix874 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_6.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_10_5_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_6.r suffix875 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_6.r ([0, 0, 21, 0, 3806112802322520498, 17, 3607540779368586074, 3842511069465548970, 611, 611, 4032053782538885146, 3806235870256699850, 4265892817240333250, 0, 779, 779, 779, 611, 779, 779, 611, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 611, 611, 779, 779, 611, 611, 779, 611, 779, 1846481657614544422, 611, 611, 4607830152718900022, 611, 611, 779, 779, 3601810981248388002, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 4609930764325999614, 0, 611, 611, 3996086575426443178, 611, 611, 611, 611, 611, 727, 611, 611, 611, 611, 611, 611, 611, 611, 0, 4312024815583106690, 4032106490327210074, 4023248755791763618, 4185721698999342754, 4609922389332005994, 727, 4312077540513552090, 4356955318836532906, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 779, 779, 779, 3818426900554416886, 779, 779, 0, 779, 779, 779, 779, 779, 611, 779, 779, 611, 611, 4025293459199935698, 1399, 611, 611, 779, 779, 4608318331100076922, 779, 611, 779, 611, 611, 4608846091870481350, 611, 611, 779, 779, 0, 0, 611, 611, 611, 611, 611, 611, 611, 0, 611] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_10_5_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_6.l suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_6.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_10_5_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_6.r suffix1059 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_6.r ([0, 2118434854340129438, 1549244048034658282, 0, 4404868553681925138, 779, 961905692925491450, 1742265120270054086, 611, 1715384036538446742, 611, 5, 1079474503827847010, 4608084685648405778, 0, 617543093364718766, 17, 779, 779, 627671811013737210, 17, 779, 410931483708939614, 611, 611, 611, 611, 754370949255526706, 420277607204912042, 1367, 611, 825130707922623710, 17, 611, 611, 611, 611, 5, 510226402918792178, 853537869942225346, 546518919360281606, 1014682913100265618, 1407850111312066370, 970130143307627034, 2308694972594655238, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 5, 1498503160916866250, 1015879060699477946, 17, 4179345563046532970, 1856619385892894050, 4149171020239991870, 0, 611, 611, 611, 611, 611, 611, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_10_5_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_6.l suffix1178 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_6.l ([4610155542155207762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_10_5_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_6.r suffix1179 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.l T3_10.r T4_5.r T5_6.r ([0, 0, 779, 779, 779, 779, 779, 779, 779, 779, 4608484710211339862, 0, 779, 779, 779, 779, 779, 779, 779, 779, 611, 611, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 611, 611, 779, 779, 779, 779, 779, 779, 0, 779, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 1507157769360996610, 1150722488300976906, 13, 0, 1977076917320069814, 611, 611, 611, 779, 611, 611, 611, 611, 611, 611, 779, 1264610297021200018, 611, 611, 611, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 4520030734143121042, 0, 779, 611, 779, 779, 779, 779, 779, 779, 611, 611, 779, 779, 611, 611, 779, 779, 779, 611, 779, 779, 779, 779, 779, 611, 611, 779, 611, 611, 611, 779, 779, 1435694091546392314, 989191173077727594, 1552778705292171466, 1201018547639884394, 4607657439707777414, 1776590894681906302, 1362250933215091538, 4608977385272616326, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 779, 779, 611, 779, 611, 779, 1200693118035294722, 1408034596833598146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_10_5_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_6.l suffix1352 = some suffix1353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_6.l ([3484153088647667718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1353
  | decide +kernel

theorem ok_root_10_5_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_6.r suffix1353 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.l T4_5.l T5_6.r ([0, 4320838801582891246, 4465314628914549326, 3173598331757182982, 2865010274052600310, 3372253676736962566, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 3120237068541558790, 3406695170466373638, 4184554879659799670, 3129024146343575982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_10_5_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_6.l suffix1390 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_10_5_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_6.r suffix1390 = some suffix1469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.l T4_5.r T5_6.r ([0, 9, 4609851951466337290, 4105720759086626474, 3345574756730061390, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 3120376684959180130, 0, 611, 611, 1399, 727, 611, 611, 1399, 611, 611, 611, 727, 611, 611, 1399, 611, 611, 611, 9, 611, 611, 9, 611, 611, 611, 611, 611, 9, 2958150994185814830, 2823033779774825898, 0, 611, 611, 611, 611, 611, 611, 0, 611, 611, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1469
  | decide +kernel

theorem ok_root_10_5_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_6.l suffix1469 = some suffix1470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_6.l ([2957257711415250950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1470
  | decide +kernel

theorem ok_root_10_5_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_6.r suffix1470 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.r T4_5.l T5_6.r ([0, 5, 1768245699784208582, 2363886074297307142, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 5, 5, 1097586419217462658, 1832567103027146918, 5, 5, 0, 611, 611, 611, 611, 611, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_10_5_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_6.l suffix1518 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_10_5_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_6.r suffix1518 = some suffix1615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.l T2_11.r T3_10.r T4_5.r T5_6.r ([0, 2247293207916220998, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 2175235094094747050, 0, 611, 611, 779, 611, 611, 611, 779, 611, 611, 611, 611, 611, 611, 611, 1328549414133822810, 611, 611, 611, 611, 611, 611, 611, 779, 611, 611, 611, 611, 611, 611, 611, 611, 611, 1535222459123365074, 1052791829969237834, 1490344242608862970, 1044004026074527994, 1751827266574217998, 1733882729868367330, 1143312908105545058, 1116457984977794866, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 4312139984006952914, 1264324552620505074, 1246551548285155738, 1976796012668212306, 1958763626835416818, 5, 1328056695435294674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1615
  | decide +kernel

theorem ok_root_10_5_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_6.l suffix1615 = some suffix1615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1615
  | decide +kernel

theorem ok_root_10_5_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_6.r suffix1615 = some suffix1616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.l T4_5.l T5_6.r ([3431749661087856386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1616
  | decide +kernel

theorem ok_root_10_5_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_6.l suffix1616 = some suffix1616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1616
  | decide +kernel

theorem ok_root_10_5_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_6.r suffix1616 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.l T4_5.r T5_6.r ([3743226404070735398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel

theorem ok_root_10_5_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_6.l suffix1617 = some suffix1617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1617
  | decide +kernel

theorem ok_root_10_5_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_6.r suffix1617 = some suffix1618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.r T4_5.l T5_6.r ([4040314765430486546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1618
  | decide +kernel

theorem ok_root_10_5_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_6.l suffix1618 = some suffix1618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1618
  | decide +kernel

theorem ok_root_10_5_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_6.r suffix1618 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.l T3_10.r T4_5.r T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_10_5_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_6.l suffix1619 = some suffix1619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1619
  | decide +kernel

theorem ok_root_10_5_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_6.r suffix1619 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.l T4_5.l T5_6.r ([3590823359337558974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_10_5_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_6.l suffix1620 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_10_5_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_6.r suffix1620 = some suffix1621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.l T4_5.r T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1621
  | decide +kernel

theorem ok_root_10_5_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_6.l suffix1621 = some suffix1621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1621
  | decide +kernel

theorem ok_root_10_5_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_6.r suffix1621 = some suffix1622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.r T4_5.l T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1622
  | decide +kernel

theorem ok_root_10_5_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_6.l suffix1622 = some suffix1622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1622
  | decide +kernel

theorem ok_root_10_5_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_6.r suffix1622 = some suffix1623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_9.r T2_11.r T3_10.r T4_5.r T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1623
  | decide +kernel

theorem ok_root_10_5_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_6.v) T1_9 T2_11 T3_10 T4_5 T5_6 suffix742 = some suffix1623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_11 T3_10 T4_5 T5_6 suffix743 = some suffix1623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1615)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
            · exact ok_root_10_5_6_b0
            · exact ok_root_10_5_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
            · exact ok_root_10_5_6_b2
            · exact ok_root_10_5_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_10_5_6_b4
            · exact ok_root_10_5_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
            · exact ok_root_10_5_6_b6
            · exact ok_root_10_5_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
            · exact ok_root_10_5_6_b8
            · exact ok_root_10_5_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_10_5_6_b10
            · exact ok_root_10_5_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
            · exact ok_root_10_5_6_b12
            · exact ok_root_10_5_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_10_5_6_b14
            · exact ok_root_10_5_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1615)
            · exact ok_root_10_5_6_b16
            · exact ok_root_10_5_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
            · exact ok_root_10_5_6_b18
            · exact ok_root_10_5_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
            · exact ok_root_10_5_6_b20
            · exact ok_root_10_5_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_10_5_6_b22
            · exact ok_root_10_5_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
            · exact ok_root_10_5_6_b24
            · exact ok_root_10_5_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_10_5_6_b26
            · exact ok_root_10_5_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
            · exact ok_root_10_5_6_b28
            · exact ok_root_10_5_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_10_5_6_b30
            · exact ok_root_10_5_6_b31

theorem ok_root_10_5_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_7.l suffix1624 = some suffix1698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_7.l ([0, 17, 17, 0, 17, 611, 611, 611, 611, 611, 17, 17, 0, 611, 611, 611, 611, 611, 727, 611, 611, 611, 611, 611, 611, 611, 17, 2499505590597994190, 17, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 611, 611, 611, 17, 611, 611, 17, 611, 611, 17, 17, 17, 3539836090333681922, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1698
  | decide +kernel

theorem ok_root_10_5_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_7.r suffix1698 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_5.l T5_7.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_10_5_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_7.l suffix1699 = some suffix1939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_7.l ([0, 3508311697495006002, 17, 3796542013315341582, 0, 17, 779, 17, 779, 17, 779, 779, 611, 17, 779, 2747202742501997750, 611, 17, 779, 779, 17, 611, 2855289176361737422, 17, 611, 17, 779, 17, 2341878329253915814, 0, 779, 779, 779, 779, 2747202682364017958, 779, 2747202596464631198, 779, 779, 779, 779, 2873303471758392702, 779, 779, 2314856370720763470, 0, 3887520634560845978, 727, 727, 727, 611, 611, 611, 727, 611, 727, 727, 727, 611, 611, 611, 611, 611, 17, 3833072750151342602, 17, 611, 611, 611, 611, 3526326246294731498, 0, 3851658937371728082, 727, 727, 3806464448240032274, 727, 727, 727, 727, 727, 727, 727, 3824206236719520322, 727, 727, 727, 3760513443912866934, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 0, 727, 727, 727, 611, 17, 727, 727, 611, 727, 611, 727, 611, 727, 611, 727, 17, 611, 17, 17, 611, 611, 727, 611, 611, 611, 727, 0, 727, 727, 779, 727, 611, 727, 779, 727, 611, 611, 727, 727, 611, 611, 727, 727, 4607680614381055478, 2927346761801219358, 3535332917150719622, 2927346641508531670, 611, 1828467173222281030, 779, 779, 611, 611, 727, 727, 611, 611, 611, 727, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 611, 727, 727, 727, 727, 1900525007820181126, 17, 1819459991231221558, 727, 727, 727, 727, 611, 727, 727, 727, 2431949934990437670, 2396025922104160254, 4012715263019006690, 17, 4535211975294066134, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 2341878268768185590, 0, 4607609691712519546, 1774423840221507430, 611, 611, 611, 611, 4608199007861956070, 4188902589605720062, 2269820133405052806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1939
  | decide +kernel

theorem ok_root_10_5_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_7.r suffix1939 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.l T4_5.r T5_7.r ([0, 17, 3305649534025686030, 2251806491308526726, 2215777436599823862, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_10_5_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_7.l suffix1946 = some suffix1995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_7.l ([0, 17, 1360092657341406390, 17, 545802278523632870, 1085373707146057970, 17, 0, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 611, 1013315812392697054, 573260111523346778, 546669062512441986, 122455529724312846, 17, 17, 2967878328288962626, 17, 825645837043366690, 464456327922449814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1995
  | decide +kernel

theorem ok_root_10_5_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_7.r suffix1995 = some suffix1996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_9.l T2_11.l T3_10.r T4_5.l T5_7.r ([1495201659057380354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1996
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_11
