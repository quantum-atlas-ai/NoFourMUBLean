import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix1176 : List ℕ := []
private def suffix1175 : List ℕ := [3027791445357076478] ++ suffix1176
private def suffix1173 : List ℕ := [2415961304162258174, 0] ++ suffix1175
private def suffix1172 : List ℕ := [0] ++ suffix1173
private def suffix1165 : List ℕ := [0, 0, 21, 318578688078262802, 21, 7804739151169770, 0] ++ suffix1172
private def suffix1160 : List ℕ := [0, 2363114376974751986, 792629159702993066, 1790230825686529266, 13] ++ suffix1165
private def suffix1159 : List ℕ := [672453961122314722] ++ suffix1160
private def suffix1158 : List ℕ := [21] ++ suffix1159
private def suffix1157 : List ℕ := [636759032467553694] ++ suffix1158
private def suffix1152 : List ℕ := [0, 8439866735123354, 13, 7864753040096066, 13] ++ suffix1157
private def suffix1151 : List ℕ := [5921355075984762] ++ suffix1152
private def suffix1149 : List ℕ := [0, 13] ++ suffix1151
private def suffix1148 : List ℕ := [0] ++ suffix1149
private def suffix1124 : List ℕ := [0, 5, 0, 5, 21, 6855044220983778, 5, 21, 8274608708245178, 5, 21, 5, 6678744705497714, 5, 21, 5, 5, 21, 8318726326851610, 6943167923976650, 21, 7364350284470930, 21, 21] ++ suffix1148
private def suffix1119 : List ℕ := [0, 21, 6529924264225314, 21, 21] ++ suffix1124
private def suffix1116 : List ℕ := [0, 1060063410403670922, 771797206259727534] ++ suffix1119
private def suffix1113 : List ℕ := [0, 17, 986296347218205814] ++ suffix1116
private def suffix985 : List ℕ := [0, 7662315532727474, 954283741050418298, 7117991984133770, 5, 0, 8370229448536830, 774509192122487606, 8353405691995078, 207161870949765870, 1695, 423123099840410526, 8037063910728882, 8827857387672454, 1683, 1166428058135328138, 8731602966971690, 567449952300627138, 1695, 1695, 8344943947638298, 216169387381724450, 8246740465054882, 873271724491814090, 8273991704827074, 108082387106730974, 7750405051692482, 404941378011788522, 7966471803155850, 8722098104620170, 1683, 1152697210974303874, 8616978888295962, 468370477081097602, 1695, 657441989259351786, 8230354245453522, 81061097988543962, 918730043909584786, 8538337332266954, 315248578839693066, 0, 1695, 368693339823797354, 7769040591250778, 8520324659795010, 6924787250681402, 5, 21, 8239124409996482, 1695, 1695, 8028585028486850, 8854541348181418, 1699, 269869499807692634, 7760570303162186, 8547004316988994, 7311085459256978, 341522002378487194, 21, 8405786480358706, 6836525731518266, 5, 21, 5, 1695, 252056647453636490, 7922808624351074, 8704814560441978, 7241205326117282, 260580602497988674, 21, 8388485756344058, 180140254223439986, 8098970465970258, 8714069694584770, 7697009934424154, 7179066368604386, 0, 8246448256341506, 13, 9, 13, 7776509779072730, 503844613526500906, 21, 8669132534396290, 251810160345069634, 13, 8572727806797546, 13, 8194169012328698, 756239706151786442, 8194929355286402, 8985654100178594, 13, 8590070817720234, 13, 8246670667463066, 13, 21, 13, 882410864243882306, 8476438238488850, 207161878511610018, 0, 7345994919917434, 287434620251666066, 21, 21, 21, 7688998977124754, 233892517928499298, 21, 8616664693634866, 7214499353754146, 215412450256746738, 21, 21, 7759088573651458, 359808589608343802, 21, 21, 21, 8923874250742322, 21, 8643443277494522] ++ suffix1113
private def suffix896 : List ℕ := [0, 21, 6098247817610930, 5975548277819346, 5844350564068122, 0, 303160876470929146, 1695, 9, 7584615328269562, 5576215999809466, 1695, 21, 21, 6073513090169322, 1695, 7093009016752034, 7866193073366650, 5818511705254522, 1695, 21, 7567348951279410, 150090874856703938, 7003592555390530, 9, 9, 21, 6643373237323562, 21, 21, 6134424232991362, 1927, 21, 7786727580239666, 5861933816613602, 1927, 21, 21, 7883724446369922, 21, 0, 21, 1695, 21, 21, 21, 5764893050169282, 21, 95622326088215282, 1699, 21, 21, 21, 6152152227867250, 21, 21, 21, 21, 21, 21, 21, 21, 1931, 21, 21, 21, 21, 21, 21, 6466918792661330, 21, 21, 0, 9, 7143926124046154, 9, 21, 21, 6362508295523042, 7486947570551210, 7795222966994906, 21, 7038887585622562, 21, 7680053436000818, 21, 21, 5482133748170254, 21] ++ suffix985
private def suffix734 : List ℕ := [0, 0, 17, 3625402964916049162, 5, 5, 4589173197969045722, 4291935099256649474, 13, 3859590350669985778, 5, 13, 13, 13, 17, 13, 0, 2594711832253870710, 5, 1415969765947298246, 1579127653007356334, 5, 1235386281144275454, 2946247045146473514, 2650632270556861682, 1254244172576035350, 1687600822566646574, 2783651978159322482, 5, 1132181390624813918, 1543222035008713638, 2270751365342950390, 1172898136234799846, 2523308824853321218, 13, 1105721832482272254, 13, 2414673167390865098, 5, 997187441657902330, 5, 2470673003239233018, 3323662506021656698, 0, 2756208833242994322, 1140661360833590378, 5, 5, 996669000190522834, 0, 4607856176060312234, 4607881920396720650, 13, 4607495875305655090, 4607301858907921154, 3825473637557213410, 4608414899081833494, 4608643150823976014, 13, 4608208138937134398, 4150128633995008778, 13, 13, 4427042854799072258, 13, 13, 13, 4608040377590443622, 13, 13, 0, 1683, 2858114512093288154, 1683, 1931063482618762546, 1695, 2866910604839008082, 1695, 1687807529897063786, 1683, 3155651153932343498, 1683, 2237589731534870338, 1699, 3191548009099114906, 1695, 2021443337331423194, 2293422933046025494, 13, 1695, 13, 2838292516745198058, 2614665045425608706, 1695, 1615569616027539098, 1927, 13, 1683, 13, 1927, 2903194488001575386, 1927, 1904077068396083338, 2219232285330511986, 3670676452807802078, 3181969063546854002, 0, 1699, 2947597286038829042, 1695, 1615402885061801498, 3134511681468168826, 1234995522977134658, 5, 2319777425547698174, 3353431304417565386, 1699, 1699, 3490929420828532198, 3334916155436120914, 1271512586998775230, 1849722254674360722, 2774600779896453834, 5, 961000606019876946, 1480189162886788882, 1077439518434392362, 3490989468901236734, 2974988198766869218, 1699, 1696823524212996450, 3359840722533146558, 5, 1086811693897481654, 1669366966189554210, 1678941161206577554, 3296920807782406610, 1838999175853349154, 13, 1271058255228959226, 3072853531195202450, 0, 13, 13, 13, 2379439926262110770, 13, 844697650786728042, 13, 13, 1714516866374859242, 13, 2830195712136109294, 13, 1236915403288501082, 13, 13, 13, 13, 13, 1324793504890617578, 1480540791078861490] ++ suffix896
private def suffix584 : List ℕ := [0, 17, 0, 17, 17, 17, 17, 17, 17, 17, 3472281783786358890, 17, 17, 17, 17, 17, 17, 17, 2350886396335294634, 0, 2431951138256447170, 2504007993929827586, 1540528846936491330, 1487135711888835510, 17, 2431950674350327298, 1477188417164273106, 1342554657300468754, 2558052004880263202, 1695, 1468357122732230282, 1388100440422106290, 17, 1695, 1414138202568066898, 1094742397305238850, 17, 2251806028418069922, 9, 17, 1103986687344882938, 2368900580113385626, 2467978621225944962, 1243308726276990794, 1149532367387354562, 17, 2341878329364023354, 1148425571259418610, 842681100394550874, 17, 17, 0, 17, 1351087211003638954, 17, 17, 1531231843999967218, 1170943337292666450, 17, 1513217071619368778, 17, 860194602344560442, 3161534182549088834, 0, 17, 4345980041677458242, 3440757419172899506, 3994699279751965370, 17, 3679447640625523418, 3913635568336944398, 4607435144391241150, 4336973262469410294, 17, 3805547691818347338, 17, 4607223540060212958, 2224785928781720314, 0, 1927, 1683, 1695, 1683, 2648124280186440282, 1695, 1432152918518720914, 1695, 3278628403674725654, 1683, 1819533336075312398, 1683, 2981390939677830374, 1699, 1594283062723296542, 1695, 2612095071244847770, 1927, 1170952421557938642, 1695, 17, 1495442593531539454, 1170943805241502258, 1695, 3053448057393651078, 1927, 1450167282742730262, 1927, 1927, 1324066621401132446, 1927, 3044440282136800018, 1738397408961588018, 0, 17, 1576266494142537266, 1513217737149417962, 1695, 17, 17, 1423145349021362618, 2828268612300934318, 1699, 1594283010781539550, 1699, 3071462583365094750, 1720383714172062862, 1432153096789954046, 17, 17, 725086758956513850, 1188957820665358938, 2927346811521945142, 1378109859468643630, 1699, 1179950994015456838, 17, 1711373737949801002, 1360093705036479082, 3098482267390364718, 0, 2522020686834211870, 815501731300231826, 573426916253628762, 2278827341409905634, 5151568340490930, 1, 824166363660214230, 519664550860468222, 302749833845567486, 364798023646510894] ++ suffix734
private def suffix583 : List ℕ := [7258394880423194] ++ suffix584
private def suffix582 : List ℕ := [6160077269420066] ++ suffix583
private def suffix579 : List ℕ := [0, 3571360426315605538, 2927345397006938966] ++ suffix582
private def suffix574 : List ℕ := [0, 17, 17, 17, 2603087417307604538] ++ suffix579
private def suffix573 : List ℕ := [0] ++ suffix574
private def suffix570 : List ℕ := [0, 2666138112410405314, 5738479310441338] ++ suffix573
private def suffix562 : List ℕ := [0, 0, 17, 3706468243115501562, 0, 17, 4147819961889774338, 0] ++ suffix570
private def suffix560 : List ℕ := [3305647711452257830, 3377854309822463998] ++ suffix562
private def suffix558 : List ℕ := [2829003842235920334, 0] ++ suffix560
private def suffix556 : List ℕ := [2631755854695107998, 0] ++ suffix558
private def suffix555 : List ℕ := [6871991893237294] ++ suffix556
private def suffix552 : List ℕ := [0, 1263903210435198566, 7056434784088022] ++ suffix555
private def suffix550 : List ℕ := [0, 13] ++ suffix552
private def suffix549 : List ℕ := [1516455240355228290] ++ suffix550
private def suffix548 : List ℕ := [835479604173638958] ++ suffix549
private def suffix547 : List ℕ := [13] ++ suffix548
private def suffix546 : List ℕ := [2819689185653181354] ++ suffix547
private def suffix545 : List ℕ := [2999402333938567938] ++ suffix546
private def suffix512 : List ℕ := [0, 1210263338096931638, 2237651305866471010, 0, 1116562879868223886, 13, 378034268249870774, 1238230420218622782, 8757609745064550, 585464059352363678, 1580759130499687522, 13, 801637193912435646, 1683, 1544677504456889626, 270212691135038530, 918730534399411290, 9, 485847808339186662, 13, 9, 13, 13, 1628983659712653698, 13, 144111519375484202, 13, 1724522422246147802, 297234305596557002, 1079588484956559218, 1089207012067682658, 13, 153118683628497066] ++ suffix545
private def suffix482 : List ℕ := [0, 9, 1334888226575361490, 2272683039891314570, 1244553588185922042, 0, 9, 9, 825894684572599898, 637745078007407722, 9, 5, 1336633804362503610, 9, 709012720183318738, 1683, 9, 8248548694639978, 9, 9, 466651825956087170, 9, 1151968056224024298, 546917763919722906, 16695469883796570, 9, 9, 8380377917343706, 9, 169853140371860370] ++ suffix512
private def suffix405 : List ℕ := [0, 13, 13, 4517167608875607714, 13, 0, 13, 9, 2712328532401984062, 13, 1659471768562692494, 13, 13, 2083451466641822142, 13, 3036974269297300478, 13, 1668918145403408870, 13, 13, 9, 13, 9, 13, 13, 1524873102498567110, 13, 13, 13, 13, 0, 13, 13, 13, 4473341073794287874, 13, 13, 13, 4609021082591234914, 13, 13, 13, 13, 0, 13, 13, 2417096001625752626, 13, 1683, 13, 1683, 13, 13, 13, 2849815399005005522, 13, 1683, 13, 1683, 13, 13, 13, 13, 13, 2024319662256552286, 13, 13, 13, 13, 13, 1683, 13, 13, 13, 13, 13, 13] ++ suffix482
private def suffix280 : List ℕ := [0, 3652426096107014170, 4111792373554079554, 9, 3571976102233998890, 3314656278354659450, 0, 17, 3931648542449616658, 3269620239366424298, 3634410864618423650, 17, 17, 17, 3359691622004016698, 3859591695319959858, 4436051485568018594, 3571361405558270026, 4183849743952209682, 17, 4102785447898523914, 3323663597595945146, 3769519015914096602, 9, 13, 17, 3206568831097743026, 3458771097172420802, 13, 13, 17, 3616396156284176506, 2846282132409911330, 0, 9, 9, 2558051790685742618, 2657376345699099698, 9, 3062454803097831122, 3270243542905349362, 9, 9, 2756210234201081746, 3071478546710390146, 1766034137717384706, 1730800261836334138, 9, 9, 2396369465134474506, 9, 13, 9, 2549044333648889882, 2720461130285483666, 9, 1505751800956577082, 4084771711940368826, 4607530993493850458, 3405467134787066202, 3824894129155258506, 3580368750740740610, 0, 4336973281137593074, 4607672038656207458, 4057750216429664842, 4607619022183778714, 17, 4607302851631041290, 3706469642786777738, 4472080393886788210, 4607418171744476366, 4608336100410338210, 4607927459446746214, 4318959363194092854, 4607927365208902822, 3940656256885246674, 13, 3562354171352320762, 4309950244828826426, 13, 4607830067145846166, 2990397569777244810, 0, 3562354473060325682, 4472475287863781226, 2342846604891649850, 1683, 1683, 1683, 1683, 1683, 3824258167588526994, 1683, 2748588479481911762, 3344292923637242042, 3751523780992703774, 1683, 2333743304920800042, 1683, 3368699199667075570, 13, 9, 2136826837704123986, 2900325190088256098, 3535330551930309146, 1648966763885652170, 1683, 3824081833679658166, 13, 2568373722276698842, 2848957781347408386, 3517318544511770070, 1683, 2018253497652223142, 1683, 13, 9, 3368698065486858594, 2350885641125431754, 2459480895697242402, 3154182355356256898, 3796539390052633630, 2360112734198774814, 2397036701187443846] ++ suffix405
private def suffix279 : List ℕ := [2722655746901883170] ++ suffix280
private def suffix278 : List ℕ := [13] ++ suffix279
private def suffix277 : List ℕ := [3770195714891446506] ++ suffix278
private def suffix276 : List ℕ := [0] ++ suffix277
private def suffix272 : List ℕ := [0, 13, 3994698306376435026, 3396273495576982294] ++ suffix276
private def suffix265 : List ℕ := [0, 9, 3796540717348636234, 17, 3472281784402740938, 9, 3098483033106572642] ++ suffix272
private def suffix264 : List ℕ := [3922641086351746970] ++ suffix265
private def suffix263 : List ℕ := [0] ++ suffix264
private def suffix257 : List ℕ := [0, 3544339430365120746, 3170540884321724634, 5, 3215577018318969242, 1613461428889623330] ++ suffix263
private def suffix240 : List ℕ := [0, 3449763786474891482, 17, 0, 3724482822696364082, 13, 3517317600262441018, 4201863433935136610, 3949662546651654378, 0, 3724483612491835514, 4093778094808926218, 17, 3814555183852054634, 4300943745653385754, 4040516123511851298, 0] ++ suffix257
private def suffix227 : List ℕ := [3080854760964057666, 0, 1822218656780655426, 3090913402319543210, 0, 2982995163791030410, 2810253161559759306, 2399046871159928898, 0, 0, 962311380440972242, 6670196265377318, 3000184635173834750] ++ suffix240
private def suffix216 : List ℕ := [1883781198712532078, 2703770062736858550, 3305648500791663594, 17, 2044640350313893078, 2252297557442375270, 2744082971030976450, 0, 0, 2357665615558623230, 1758560076384751614] ++ suffix227
private def suffix187 : List ℕ := [0, 17, 0, 13, 2244551841412762610, 2919933455257029434, 2098796182156603262, 2667573546676284454, 0, 0, 0, 4608466784447300954, 4608295166177772970, 0, 13, 4103197082354813274, 4446257904024717138, 4419047190235465682, 4301909619248941402, 3960194599718733962, 13, 1767003560713834494, 0, 0, 4445426673251076506, 4364353083588553466, 3950817964657560106, 3788705970065443562, 0] ++ suffix216
private def suffix168 : List ℕ := [3242596745883303350, 0, 0, 0, 2677337209545435506, 3100385303293471002, 4608617194378199254, 4608282298255294970, 0, 4356908076170575878, 0, 21, 4608198924366030066, 4607943726016238930, 0, 4608005324227200738, 4607723780489283450, 0, 0] ++ suffix187
private def suffix164 : List ℕ := [13, 3308228185155921466, 3325644449222887186, 4607504586431059378] ++ suffix168
private def suffix161 : List ℕ := [3306051151932955034, 4562722727449851514, 3670438565109127562] ++ suffix164
private def suffix158 : List ℕ := [4607478703276472642, 3143517692400982530, 4255907327149578418] ++ suffix161
private def suffix154 : List ℕ := [0, 0, 3424303860907993818, 0] ++ suffix158
private def suffix94 : List ℕ := [258433608014452210, 340087740805779670, 1414182949774947414, 0, 2720182849814304754, 0, 0, 17, 3279959682355981422, 0, 4031229761135426146, 3904627896016964050, 4482037345363704862, 4607206265245551546, 4607584720189794834, 3679448566498036482, 4247340979187272838, 17, 4255907696398248930, 3242598922395257722, 4093778452642925918, 3977213220173548370, 2946408398979624110, 3562353834588957950, 0, 17, 3431750038540602258, 17, 3733491170193025842, 2873304693447330934, 17, 3206570842249194822, 3053448361481636850, 3526634132499631174, 3287635430008294346, 17, 3035433588849233102, 17, 0, 2831095780299063302, 0, 4382122859731791510, 3207832217789672622, 4282928949957193286, 0, 3751505216770804822, 17, 3922641959271468054, 3598383738911960606, 3251606676215417926, 3580870519952026766, 3413736103472172078, 3724483404493204474, 3931648935510821858, 3440757262973848902, 17, 3805548840810597686, 17, 3263897006583332870, 4309950505023221270] ++ suffix154
private def suffix0 : List ℕ := [0, 7154445850122658, 0, 211871491253278706, 0, 7462180923279474, 0, 7075707971413106, 7190168640087202, 2756210847269497610, 1406288565282047170, 0, 378311009123387486, 2792239876040469242, 2522772254383863642, 2308125594871017510, 0, 0, 21, 517922158650183158, 105308957805629438, 0, 329587761652633598, 1765418392729718238, 0, 6309764148607810, 0, 427850062965521470, 17, 2098685265906645514, 17, 5941028387990394, 508915474825030694, 1828469864099719778, 0, 681909914292215806, 2505700705226505470, 3546409227082849910, 0, 1828468150625849318, 2693159657574272054, 3225558970951430142, 3652425433067769478, 3359691936846036270, 3350685108085885690, 4607609686608195582, 4183850205623586046, 366017346154369022, 1549246180865527454, 2144767484919684510, 2765217843080850582, 3244132705850011286, 3958670695782903694, 1576266125362040662, 17, 2882309973410553190, 17, 4120965566015045630, 17, 2413936600274357422, 3386713208833724102, 887596150917001038, 2081128572242005990, 2783231134046883190, 0, 17, 2684153050856836174, 2783232113642662722, 0, 17, 17, 17, 17, 3125505333428162006, 17, 17, 3607390372711107718, 17, 17, 17, 17, 17, 2107692963652873486, 2612095839012137954, 2612095941210820030, 2801247048980376622, 17, 2422944211837070598, 0, 4165940955711016958, 0, 3580368585918213286, 3188556426903080646, 2326452261249661922] ++ suffix94

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_7.v).add T2_8.v).add v.v) T1_7 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix94 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix94 = some suffix154 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix154 = some suffix158 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix158 = some suffix161 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix161 = some suffix164 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix164 = some suffix168 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix168 = some suffix187 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix187 = some suffix216 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix216 = some suffix227 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix227 = some suffix240 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_10.v).add v.v) T1_7 T2_8 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix240 = some suffix240 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix240 = some suffix257 := by decide +kernel

private noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_10.v).add T4_2.v).add v.v) T1_7 T2_8 T3_10 T4_2 v

private theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix257 = some suffix257 := by decide +kernel

private theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix257 = some suffix263 := by decide +kernel

private theorem ok_root_10_2_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.l T3_10.l T4_2.l T5_2.l suffix264 = some suffix265 := by decide +kernel

private theorem ok_root_10_2_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.l T3_10.l T4_2.l T5_2.r suffix265 = some suffix265 := by decide +kernel

private theorem ok_root_10_2_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.l T3_10.l T4_2.r T5_2.l suffix265 = some suffix265 := by decide +kernel

private theorem ok_root_10_2_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.l T3_10.l T4_2.r T5_2.r suffix265 = some suffix265 := by decide +kernel

private theorem ok_root_10_2_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.l T3_10.r T4_2.l T5_2.l suffix265 = some suffix272 := by decide +kernel

private theorem ok_root_10_2_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.l T3_10.r T4_2.l T5_2.r suffix272 = some suffix276 := by decide +kernel

private theorem ok_root_10_2_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.l T3_10.r T4_2.r T5_2.l suffix276 = some suffix277 := by decide +kernel

private theorem ok_root_10_2_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.l T3_10.r T4_2.r T5_2.r suffix277 = some suffix277 := by decide +kernel

private theorem ok_root_10_2_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.r T3_10.l T4_2.l T5_2.l suffix277 = some suffix278 := by decide +kernel

private theorem ok_root_10_2_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.r T3_10.l T4_2.l T5_2.r suffix278 = some suffix279 := by decide +kernel

private theorem ok_root_10_2_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.r T3_10.l T4_2.r T5_2.l suffix279 = some suffix280 := by decide +kernel

private theorem ok_root_10_2_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.r T3_10.l T4_2.r T5_2.r suffix280 = some suffix280 := by decide +kernel

private theorem ok_root_10_2_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.r T3_10.r T4_2.l T5_2.l suffix280 = some suffix405 := by decide +kernel

private theorem ok_root_10_2_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.r T3_10.r T4_2.l T5_2.r suffix405 = some suffix482 := by decide +kernel

private theorem ok_root_10_2_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.r T3_10.r T4_2.r T5_2.l suffix482 = some suffix512 := by decide +kernel

private theorem ok_root_10_2_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.r T3_10.r T4_2.r T5_2.r suffix512 = some suffix545 := by decide +kernel

private theorem ok_root_10_2_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.l T3_10.l T4_2.l T5_2.l suffix545 = some suffix545 := by decide +kernel

private theorem ok_root_10_2_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.l T3_10.l T4_2.l T5_2.r suffix545 = some suffix545 := by decide +kernel

private theorem ok_root_10_2_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.l T3_10.l T4_2.r T5_2.l suffix545 = some suffix545 := by decide +kernel

private theorem ok_root_10_2_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.l T3_10.l T4_2.r T5_2.r suffix545 = some suffix545 := by decide +kernel

private theorem ok_root_10_2_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.l T3_10.r T4_2.l T5_2.l suffix545 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.l T3_10.r T4_2.l T5_2.r suffix546 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.l T3_10.r T4_2.r T5_2.l suffix546 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.l T3_10.r T4_2.r T5_2.r suffix546 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.r T3_10.l T4_2.l T5_2.l suffix546 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.r T3_10.l T4_2.l T5_2.r suffix546 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.r T3_10.l T4_2.r T5_2.l suffix546 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.r T3_10.l T4_2.r T5_2.r suffix546 = some suffix546 := by decide +kernel

private theorem ok_root_10_2_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.r T3_10.r T4_2.l T5_2.l suffix546 = some suffix547 := by decide +kernel

private theorem ok_root_10_2_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.r T3_10.r T4_2.l T5_2.r suffix547 = some suffix548 := by decide +kernel

private theorem ok_root_10_2_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.r T3_10.r T4_2.r T5_2.l suffix548 = some suffix549 := by decide +kernel

private theorem ok_root_10_2_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.r T3_10.r T4_2.r T5_2.r suffix549 = some suffix550 := by decide +kernel

private theorem ok_root_10_2_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_10.v).add T4_2.v).add T5_2.v) T1_7 T2_8 T3_10 T4_2 T5_2 suffix263 = some suffix550 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_7 T2_8 T3_10 T4_2 T5_2 suffix264 = some suffix550
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix545)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix277)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix265)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix265)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix265)
            · exact ok_root_10_2_2_b0
            · exact ok_root_10_2_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix265)
            · exact ok_root_10_2_2_b2
            · exact ok_root_10_2_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix276)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix272)
            · exact ok_root_10_2_2_b4
            · exact ok_root_10_2_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix277)
            · exact ok_root_10_2_2_b6
            · exact ok_root_10_2_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix279)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix278)
            · exact ok_root_10_2_2_b8
            · exact ok_root_10_2_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_10_2_2_b10
            · exact ok_root_10_2_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix482)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix405)
            · exact ok_root_10_2_2_b12
            · exact ok_root_10_2_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix512)
            · exact ok_root_10_2_2_b14
            · exact ok_root_10_2_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix545)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix545)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix545)
            · exact ok_root_10_2_2_b16
            · exact ok_root_10_2_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix545)
            · exact ok_root_10_2_2_b18
            · exact ok_root_10_2_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
            · exact ok_root_10_2_2_b20
            · exact ok_root_10_2_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
            · exact ok_root_10_2_2_b22
            · exact ok_root_10_2_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
            · exact ok_root_10_2_2_b24
            · exact ok_root_10_2_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
            · exact ok_root_10_2_2_b26
            · exact ok_root_10_2_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix547)
            · exact ok_root_10_2_2_b28
            · exact ok_root_10_2_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
            · exact ok_root_10_2_2_b30
            · exact ok_root_10_2_2_b31

private theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix550 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_4 : run_root_10_2 T5_4 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_10 : run_root_10_2 T5_10 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2_11 : run_root_10_2 T5_11 suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix257 = some suffix552 := by
  have h12 : allH [] run_root_10_2 suffix552 = some suffix552 := rfl
  have h11 := prepend (f := run_root_10_2) ok_root_10_2_11 h12
  have h10 := prepend (f := run_root_10_2) ok_root_10_2_10 h11
  have h9 := prepend (f := run_root_10_2) ok_root_10_2_9 h10
  have h8 := prepend (f := run_root_10_2) ok_root_10_2_8 h9
  have h7 := prepend (f := run_root_10_2) ok_root_10_2_7 h8
  have h6 := prepend (f := run_root_10_2) ok_root_10_2_6 h7
  have h5 := prepend (f := run_root_10_2) ok_root_10_2_5 h6
  have h4 := prepend (f := run_root_10_2) ok_root_10_2_4 h5
  have h3 := prepend (f := run_root_10_2) ok_root_10_2_3 h4
  have h2 := prepend (f := run_root_10_2) ok_root_10_2_2 h3
  have h1 := prepend (f := run_root_10_2) ok_root_10_2_1 h2
  have h0 := prepend (f := run_root_10_2) ok_root_10_2_0 h1
  exact h0

private theorem ok_root_10_3 : run_root_10 T4_3 suffix552 = some suffix555 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix555 = some suffix556 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix556 = some suffix556 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix556 = some suffix556 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix556 = some suffix556 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix556 = some suffix556 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix556 = some suffix558 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix558 = some suffix560 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix560 = some suffix562 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix240 = some suffix562 := by
  have h12 : allH [] run_root_10 suffix562 = some suffix562 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

private noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_11.v).add v.v) T1_7 T2_8 T3_11 v L5

private theorem ok_root_11_0 : run_root_11 T4_0 suffix562 = some suffix562 := by decide +kernel

private theorem ok_root_11_1 : run_root_11 T4_1 suffix562 = some suffix570 := by decide +kernel

private noncomputable def run_root_11_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_11.v).add T4_2.v).add v.v) T1_7 T2_8 T3_11 T4_2 v

private theorem ok_root_11_2_0 : run_root_11_2 T5_0 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_11_2_1 : run_root_11_2 T5_1 suffix570 = some suffix573 := by decide +kernel

private theorem ok_root_11_2_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.l T3_11.l T4_2.l T5_2.l suffix574 = some suffix579 := by decide +kernel

private theorem ok_root_11_2_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.l T3_11.l T4_2.l T5_2.r suffix579 = some suffix582 := by decide +kernel

private theorem ok_root_11_2_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.l T3_11.l T4_2.r T5_2.l suffix582 = some suffix583 := by decide +kernel

private theorem ok_root_11_2_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.l T3_11.l T4_2.r T5_2.r suffix583 = some suffix584 := by decide +kernel

private theorem ok_root_11_2_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.l T3_11.r T4_2.l T5_2.l suffix584 = some suffix584 := by decide +kernel

private theorem ok_root_11_2_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.l T3_11.r T4_2.l T5_2.r suffix584 = some suffix584 := by decide +kernel

private theorem ok_root_11_2_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.l T3_11.r T4_2.r T5_2.l suffix584 = some suffix584 := by decide +kernel

private theorem ok_root_11_2_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.l T3_11.r T4_2.r T5_2.r suffix584 = some suffix584 := by decide +kernel

private theorem ok_root_11_2_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.r T3_11.l T4_2.l T5_2.l suffix584 = some suffix734 := by decide +kernel

private theorem ok_root_11_2_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.r T3_11.l T4_2.l T5_2.r suffix734 = some suffix896 := by decide +kernel

private theorem ok_root_11_2_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.r T3_11.l T4_2.r T5_2.l suffix896 = some suffix985 := by decide +kernel

private theorem ok_root_11_2_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.r T3_11.l T4_2.r T5_2.r suffix985 = some suffix1113 := by decide +kernel

private theorem ok_root_11_2_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_8.r T3_11.r T4_2.l T5_2.l suffix1113 = some suffix1116 := by decide +kernel

private theorem ok_root_11_2_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_8.r T3_11.r T4_2.l T5_2.r suffix1116 = some suffix1119 := by decide +kernel

private theorem ok_root_11_2_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_8.r T3_11.r T4_2.r T5_2.l suffix1119 = some suffix1124 := by decide +kernel

private theorem ok_root_11_2_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_8.r T3_11.r T4_2.r T5_2.r suffix1124 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.l T3_11.l T4_2.l T5_2.l suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.l T3_11.l T4_2.l T5_2.r suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.l T3_11.l T4_2.r T5_2.l suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.l T3_11.l T4_2.r T5_2.r suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.l T3_11.r T4_2.l T5_2.l suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.l T3_11.r T4_2.l T5_2.r suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.l T3_11.r T4_2.r T5_2.l suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.l T3_11.r T4_2.r T5_2.r suffix1148 = some suffix1148 := by decide +kernel

private theorem ok_root_11_2_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.r T3_11.l T4_2.l T5_2.l suffix1148 = some suffix1149 := by decide +kernel

private theorem ok_root_11_2_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.r T3_11.l T4_2.l T5_2.r suffix1149 = some suffix1151 := by decide +kernel

private theorem ok_root_11_2_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.r T3_11.l T4_2.r T5_2.l suffix1151 = some suffix1152 := by decide +kernel

private theorem ok_root_11_2_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.r T3_11.l T4_2.r T5_2.r suffix1152 = some suffix1157 := by decide +kernel

private theorem ok_root_11_2_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_8.r T3_11.r T4_2.l T5_2.l suffix1157 = some suffix1157 := by decide +kernel

private theorem ok_root_11_2_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_8.r T3_11.r T4_2.l T5_2.r suffix1157 = some suffix1158 := by decide +kernel

private theorem ok_root_11_2_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_8.r T3_11.r T4_2.r T5_2.l suffix1158 = some suffix1159 := by decide +kernel

private theorem ok_root_11_2_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_8.r T3_11.r T4_2.r T5_2.r suffix1159 = some suffix1160 := by decide +kernel

private theorem ok_root_11_2_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_11.v).add T4_2.v).add T5_2.v) T1_7 T2_8 T3_11 T4_2 T5_2 suffix573 = some suffix1160 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_7 T2_8 T3_11 T4_2 T5_2 suffix574 = some suffix1160
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix582)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix579)
            · exact ok_root_11_2_2_b0
            · exact ok_root_11_2_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix583)
            · exact ok_root_11_2_2_b2
            · exact ok_root_11_2_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
            · exact ok_root_11_2_2_b4
            · exact ok_root_11_2_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
            · exact ok_root_11_2_2_b6
            · exact ok_root_11_2_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1113)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix896)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix734)
            · exact ok_root_11_2_2_b8
            · exact ok_root_11_2_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix985)
            · exact ok_root_11_2_2_b10
            · exact ok_root_11_2_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1119)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1116)
            · exact ok_root_11_2_2_b12
            · exact ok_root_11_2_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1124)
            · exact ok_root_11_2_2_b14
            · exact ok_root_11_2_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
            · exact ok_root_11_2_2_b16
            · exact ok_root_11_2_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
            · exact ok_root_11_2_2_b18
            · exact ok_root_11_2_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
            · exact ok_root_11_2_2_b20
            · exact ok_root_11_2_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
            · exact ok_root_11_2_2_b22
            · exact ok_root_11_2_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1157)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1151)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1149)
            · exact ok_root_11_2_2_b24
            · exact ok_root_11_2_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1152)
            · exact ok_root_11_2_2_b26
            · exact ok_root_11_2_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1158)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1157)
            · exact ok_root_11_2_2_b28
            · exact ok_root_11_2_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1159)
            · exact ok_root_11_2_2_b30
            · exact ok_root_11_2_2_b31

private theorem ok_root_11_2_3 : run_root_11_2 T5_3 suffix1160 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_4 : run_root_11_2 T5_4 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_5 : run_root_11_2 T5_5 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_6 : run_root_11_2 T5_6 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_7 : run_root_11_2 T5_7 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_8 : run_root_11_2 T5_8 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_9 : run_root_11_2 T5_9 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_10 : run_root_11_2 T5_10 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2_11 : run_root_11_2 T5_11 suffix1165 = some suffix1165 := by decide +kernel

private theorem ok_root_11_2 : run_root_11 T4_2 suffix570 = some suffix1165 := by
  have h12 : allH [] run_root_11_2 suffix1165 = some suffix1165 := rfl
  have h11 := prepend (f := run_root_11_2) ok_root_11_2_11 h12
  have h10 := prepend (f := run_root_11_2) ok_root_11_2_10 h11
  have h9 := prepend (f := run_root_11_2) ok_root_11_2_9 h10
  have h8 := prepend (f := run_root_11_2) ok_root_11_2_8 h9
  have h7 := prepend (f := run_root_11_2) ok_root_11_2_7 h8
  have h6 := prepend (f := run_root_11_2) ok_root_11_2_6 h7
  have h5 := prepend (f := run_root_11_2) ok_root_11_2_5 h6
  have h4 := prepend (f := run_root_11_2) ok_root_11_2_4 h5
  have h3 := prepend (f := run_root_11_2) ok_root_11_2_3 h4
  have h2 := prepend (f := run_root_11_2) ok_root_11_2_2 h3
  have h1 := prepend (f := run_root_11_2) ok_root_11_2_1 h2
  have h0 := prepend (f := run_root_11_2) ok_root_11_2_0 h1
  exact h0

private theorem ok_root_11_3 : run_root_11 T4_3 suffix1165 = some suffix1172 := by decide +kernel

private theorem ok_root_11_4 : run_root_11 T4_4 suffix1172 = some suffix1172 := by decide +kernel

private theorem ok_root_11_5 : run_root_11 T4_5 suffix1172 = some suffix1172 := by decide +kernel

private theorem ok_root_11_6 : run_root_11 T4_6 suffix1172 = some suffix1173 := by decide +kernel

private theorem ok_root_11_7 : run_root_11 T4_7 suffix1173 = some suffix1173 := by decide +kernel

private theorem ok_root_11_8 : run_root_11 T4_8 suffix1173 = some suffix1173 := by decide +kernel

private theorem ok_root_11_9 : run_root_11 T4_9 suffix1173 = some suffix1173 := by decide +kernel

private theorem ok_root_11_10 : run_root_11 T4_10 suffix1173 = some suffix1175 := by decide +kernel

private theorem ok_root_11_11 : run_root_11 T4_11 suffix1175 = some suffix1176 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix562 = some suffix1176 := by
  have h12 : allH [] run_root_11 suffix1176 = some suffix1176 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_7.v).add T2_8.v) T1_7 T2_8 L3 L4 L5 suffix0 = some suffix1176 := by
  have h12 : allH [] run_root suffix1176 = some suffix1176 := rfl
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
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_7 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab07_08
