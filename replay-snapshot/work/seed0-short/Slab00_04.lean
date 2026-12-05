import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix1873 : List ℕ := []
private def suffix1810 : List ℕ := [0, 2589099202060675274, 0, 0, 17, 3574974103461812706, 4349610831010596898, 4610731992391923434, 0, 4611119857290679394, 4610723281360250482, 21, 21, 3701955404491584134, 3557805448186560518, 0, 17, 3837063118073984186, 3084152112982378818, 3944401213907937034, 3683297989457877002, 4584070690970371402, 17, 3274113328029844230, 13, 3602259583774475722, 3264516000788481794, 4232939453743162286, 17, 17, 17, 17, 17, 17, 17, 17, 0, 4584661050625229126, 21, 4611048496334595234, 21, 4610864182569042830, 21, 3927003791527690246, 1, 4548367348564083270, 4611225010527936646, 4611198279569326382, 1, 17, 17, 21, 17, 17, 17, 4611638503714202014, 17, 4610600171767669742, 4611233275683733790, 17, 3873091905673642878, 0, 3467768403025584254] ++ suffix1873
private def suffix1807 : List ℕ := [0, 3048758913566162950, 3274114137519632894] ++ suffix1810
private def suffix1806 : List ℕ := [3021912309420754338] ++ suffix1807
private def suffix1805 : List ℕ := [2364386279461677122] ++ suffix1806
private def suffix1804 : List ℕ := [1373595095078988282] ++ suffix1805
private def suffix1803 : List ℕ := [17] ++ suffix1804
private def suffix1802 : List ℕ := [17] ++ suffix1803
private def suffix1801 : List ℕ := [990790114912832010] ++ suffix1802
private def suffix1660 : List ℕ := [0, 0, 3845210071799416330, 4087960463728485570, 4205946711452263538, 4394464800443024214, 3988897970759362466, 4304462120078001826, 4412139939486197042, 3773293344099116122, 4124024565378835278, 4215209186383446510, 4475608913191944542, 3961876355815573154, 4177724129164199210, 4349559671823295786, 4493195988225696726, 17, 17, 9, 17, 17, 9, 17, 17, 3664924962669512538, 17, 17, 3845244955524645830, 0, 17, 17, 17, 17, 4611032367461213506, 4610483075520947210, 17, 21, 17, 4556832130958409734, 17, 17, 4611076373813863286, 4610447959977616038, 17, 4610544837570085278, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4611481062754033798, 4124651119503525746, 9, 4539122654030218730, 4610943629243606042, 0, 3647474227078316462, 4151151870878425406, 3773777387399872518, 4223345839053234182, 3907912299354932498, 4222768964480877510, 4394771555598148310, 4592319220622803446, 3102459602414493702, 3844880759855456262, 3111326013257392134, 3709755119230164998, 3800032582124925582, 4258868190373917134, 4142701969702834182, 4502282498531667974, 17, 17, 17, 17, 3565942553660655178, 9, 17, 17, 17, 17, 17, 17, 3417526110457013418, 3880873848138769302, 17, 4214417314674139606, 3755603980125716686, 0, 17, 4016136250479116294, 17, 4611234737990983878, 4610456833514520798, 17, 4538469737438625798, 17, 3908374310026821638, 4250080980098506758, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1, 17, 17, 17, 17, 17, 3854612580675436550, 3872897909187245418, 3917266583507047458, 4197077780970382326, 4611321741010071934, 3300933725648209618, 17, 9, 4503595568699860658, 9, 2922833624390993162, 3390768550102180774, 17, 17, 3408940037040719562, 3981178141160154410, 4197096527613297542] ++ suffix1801
private def suffix1659 : List ℕ := [17] ++ suffix1660
private def suffix1658 : List ℕ := [17] ++ suffix1659
private def suffix1657 : List ℕ := [2580558545655654722] ++ suffix1658
private def suffix1656 : List ℕ := [1274514337018539022] ++ suffix1657
private def suffix1655 : List ℕ := [17] ++ suffix1656
private def suffix1654 : List ℕ := [17] ++ suffix1655
private def suffix1653 : List ℕ := [17] ++ suffix1654
private def suffix1652 : List ℕ := [17] ++ suffix1653
private def suffix1651 : List ℕ := [17] ++ suffix1652
private def suffix1650 : List ℕ := [17] ++ suffix1651
private def suffix1649 : List ℕ := [3220069580661688938] ++ suffix1650
private def suffix1648 : List ℕ := [17] ++ suffix1649
private def suffix1647 : List ℕ := [17] ++ suffix1648
private def suffix1646 : List ℕ := [17] ++ suffix1647
private def suffix1645 : List ℕ := [17] ++ suffix1646
private def suffix1612 : List ℕ := [0, 13, 3511870930989680698, 13, 3836561112910980698, 13, 13, 13, 13, 13, 3038905009680844546, 13, 3372611186991899834, 13, 13, 13, 13, 17, 17, 17, 17, 13, 13, 13, 13, 17, 17, 17, 17, 13, 13, 13, 13] ++ suffix1645
private def suffix1611 : List ℕ := [13] ++ suffix1612
private def suffix1579 : List ℕ := [0, 13, 3191600785388731074, 13, 3317930273734027674, 13, 13, 13, 13, 13, 2624032883638614498, 13, 2804414363580209298, 13, 13, 13, 13, 1616145759020068462, 3255350924203985658, 17, 3629720984063765066, 13, 13, 13, 890951870374874622, 2805280777304308394, 17, 3030654273238927642, 13, 13, 13, 13] ++ suffix1611
private def suffix1578 : List ℕ := [13] ++ suffix1579
private def suffix1546 : List ℕ := [0, 17, 17, 17, 17, 17, 2976875983679538474, 17, 17, 17, 17, 17, 17, 17, 2337364918818513686, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ suffix1578
private def suffix1545 : List ℕ := [1044831272592419146] ++ suffix1546
private def suffix1512 : List ℕ := [0, 17, 2170732019244451622, 17, 17, 8695004862312134, 2134703187886753590, 324254954063326462, 2814745992835163930, 17, 963768277751022634, 17, 17, 8000844119616498, 1499694558105745202, 8414149170260738, 1977076514418402546, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ suffix1545
private def suffix1511 : List ℕ := [8845346241170234] ++ suffix1512
private def suffix1478 : List ℕ := [0, 13, 4286833113673140770, 13, 4593491304848509154, 13, 13, 13, 13, 13, 3926351629840001346, 13, 4251033015643072442, 13, 13, 13, 13, 17, 17, 17, 17, 13, 13, 13, 17, 17, 17, 17, 17, 13, 13, 13, 17] ++ suffix1511
private def suffix1477 : List ℕ := [13] ++ suffix1478
private def suffix1453 : List ℕ := [0, 13, 3898930066744716194, 13, 4142445246453926690, 13, 13, 13, 3673661866899327874, 13, 3754933368771922538, 13, 13, 13, 13, 9, 17, 17, 2273838429850586814, 3484902855861938954, 17, 3818608689340795562, 13, 13] ++ suffix1477
private def suffix1452 : List ℕ := [13] ++ suffix1453
private def suffix1421 : List ℕ := [0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3494789914541041394, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ suffix1452
private def suffix1420 : List ℕ := [1787925099161999978] ++ suffix1421
private def suffix1387 : List ℕ := [0, 17, 3021912936434223362, 17, 17, 1914025543407652774, 3548217339593804482, 2085162621787458982, 3918127995056245234, 17, 1905020169346680818, 17, 17, 990681972841672598, 2779, 1310543366199766398, 2386904406225234070, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ suffix1420
private def suffix1386 : List ℕ := [792629761591872622] ++ suffix1387
private def suffix1385 : List ℕ := [0] ++ suffix1386
private def suffix1353 : List ℕ := [0, 0, 3574655444576110370, 9, 3466639516752930298, 9, 3664357434281576346, 9, 9, 2102123501961991994, 0, 3038568973993747930, 3282137205004911666, 3826602332148859702, 9, 3556288626821162642, 9, 2705496287413965814, 2967219714552582470, 3790714427237392662, 3092224505774831210, 3380753777290630378, 3907358755380196262, 3066228443120182714, 9, 2615710279558227346, 17, 3493727566251361046, 3137915999956485674, 3174041751567442942, 3020988530390497138, 2463018222180927194] ++ suffix1385
private def suffix1277 : List ℕ := [0, 8001955266055478, 1237775111896697778, 8652170700156334, 0, 810548350407856126, 2696686356005866106, 1044832237105737310, 2859325995727014410, 1769022550595350526, 9, 1814480416038326270, 3264015861809400602, 8582290919476966, 2192441587544648234, 27018764890770990, 2292233142622095698, 944687871727103998, 2750258230414076730, 945136094853476350, 2948834080544402178, 17, 17, 1959062492409032494, 17, 9, 17, 17, 1161925307261341534, 2823032963730524834, 1273889779811380654, 2751263970021112802, 21, 8573966330714810, 8054449086155626, 0, 21, 1247081601652566386, 8248160709061562, 1400617294230800330, 21, 2182874874311482178, 8193919190462302, 2336581699316808386, 21, 8802965598418874, 21, 432343521151477194, 21, 1291214839145822858, 21, 1300841652067236202, 17, 1580533044217891250, 17, 17, 21, 9, 162126164807044958, 2363894431438170722, 17, 720574377361762466, 17, 17, 21, 1526005221760711298, 17, 1535724569551030730, 161650205885656502, 1778706353246223074, 17, 1832962591716911842, 576335596963433226, 17, 1152919039906204050, 1887004700560984778] ++ suffix1353
private def suffix1265 : List ℕ := [0, 2760705589273362598, 3129999989294170766, 3800772742427656262, 3548834411784225038, 2337041550260609030, 2562546453908267134, 3192487563158323206, 3012694984598872070, 17, 17, 17] ++ suffix1277
private def suffix1202 : List ℕ := [0, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ suffix1265
private def suffix1189 : List ℕ := [0, 13, 2319353245939040798, 2273304852382017314, 2616229300585776362, 3228147078092202958, 13, 1787901990540517382, 1607212126931215610, 1977078905301574150, 3048425442901844166, 17, 2121193964326520050] ++ suffix1202
private def suffix1107 : List ℕ := [0, 7840396354226850, 8936543617468522, 17, 801640000793826890, 7839932280032186, 72047728504531706, 8283903350958978, 0, 17, 1914029090496272250, 17, 17, 495394164948376862, 2274017318735735114, 17, 2355381170986670130, 17, 1346575692494526010, 17, 17, 8636012873092058, 1553740729129904186, 17, 1751898975982749410, 17, 17, 9, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 8320259603924666, 17, 90071260148171818, 21, 8302112906242194, 7896892673247746, 0, 17, 765611452707161290, 17, 17, 21, 756603746021951146, 17, 1089869977312814418, 17, 17, 17, 17, 21, 8962322586682618, 17, 432344556833178534, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 99077920993225170, 17, 17] ++ suffix1189
private def suffix1099 : List ℕ := [0, 4052621069089834834, 9, 4611339707267466634, 21, 4322510624923191498, 4610837458129512338, 21] ++ suffix1107
private def suffix1089 : List ℕ := [0, 4539624580499004494, 1832961111877238126, 3436242826966518386, 2679637679066561418, 4035221329099233386, 13, 3746154868228827794, 13, 3971264481460955458] ++ suffix1099
private def suffix1087 : List ℕ := [0, 9] ++ suffix1089
private def suffix1083 : List ℕ := [0, 9, 882701993591975838, 2706246953206598626] ++ suffix1087
private def suffix1080 : List ℕ := [0, 3900115550756369618, 17] ++ suffix1083
private def suffix1075 : List ℕ := [0, 5, 17, 2679639606273890450, 5] ++ suffix1080
private def suffix1072 : List ℕ := [0, 2976676506686592218, 3102142942469080906] ++ suffix1075
private def suffix1063 : List ℕ := [0, 8284920754109614, 981784585677871818, 17, 1643813190724851850, 8354623367867966, 1616104770816789410, 153120362010648142, 1986085760956971714] ++ suffix1072
private def suffix1062 : List ℕ := [0] ++ suffix1063
private def suffix1054 : List ℕ := [0, 7787328056368486, 1949676015661026194, 121594482432433574, 8617502847282002, 8300327424306074, 882621971229977370, 999795275723205474] ++ suffix1062
private def suffix1044 : List ℕ := [8291149448432410, 0, 7435664330566838, 21, 0, 755522057753185670, 8043537503460502, 1994204528730023690, 98936049139899194, 9] ++ suffix1054
private def suffix1034 : List ℕ := [0, 0, 836169793643363534, 7603489859250530, 0, 0, 1678386346902690362, 8575853635053154, 2256302499438714958, 2993226889332593510] ++ suffix1044
private def suffix1033 : List ℕ := [9] ++ suffix1034
private def suffix1020 : List ℕ := [7637185392346906, 2084014347261839402, 6696063980508418, 7346081821111714, 9, 2028836456261626850, 2191141964600018114, 3500260675355854754, 0, 9, 0, 3805548501228853514, 3297758872273426986] ++ suffix1033
private def suffix992 : List ℕ := [2399317194195343362, 0, 0, 21, 8758859082930674, 2652044044217948298, 0, 21, 21, 6589892329990338, 0, 21, 7433505418807794, 7948854223399330, 286744222976501946, 2362991233021823202, 6123102752446570, 0, 2398254770086676834, 0, 843836416530476702, 2533424331676616546, 3161936832910903354, 0, 2640161687278140186, 3099019328709409258, 0, 3233626507164227610] ++ suffix1020
private def suffix991 : List ℕ := [2444261560630122834] ++ suffix992
private def suffix989 : List ℕ := [932627924098481446, 0] ++ suffix991
private def suffix917 : List ℕ := [0, 0, 5975040469126622, 6273592403594750, 21, 6036655818346038, 0, 21, 294539065895952382, 1, 6810462937992398, 7425330447535718, 293820472225652734, 21, 0, 21, 21, 21, 6404675640523790, 22551905027633150, 256712671518310142, 0, 1, 5807898217516574, 1, 959519670408380414, 1, 5728853270744486, 69481836075986942, 526927344187194998, 987304575179513854, 17, 2630108112117452486, 1031331610637020318, 1067623277215485950, 17, 2098682961701924278, 1279027704619376190, 5904835587951450, 0, 21, 21, 21, 7030228654361630, 5693377524771698, 6369697602407710, 21, 21, 5381966885333834, 6062934142422310, 743100951642802914, 518315712681766310, 6881176691870338, 9, 5379721130540086, 0, 800136608378367630, 7688904805690438, 998057498515442394, 0, 1, 1920196460277870590, 0, 7803348763422174, 421631930809921150, 21, 7521908570459066, 88173183089983486, 1132110111722622662, 7549087298669546, 9, 1515637204413180426] ++ suffix989
private def suffix895 : List ℕ := [0, 125994287577505790, 0, 8916800286010998, 8616986059509574, 8961871797828862, 8055041531038806, 1732613654576110694, 0, 152917794298798078, 449406877484306430, 1471210512661355942, 1380592363935932414, 1480847113335085730, 0, 8609436235586758, 8151558580784398, 8477649669012226, 21, 5, 7883476179099326, 8020150436027290] ++ suffix917
private def suffix879 : List ℕ := [0, 21, 21, 21, 21, 21, 7884179384896338, 21, 7470453943413658, 21, 21, 6917344111905362, 7567980217457642, 6292572584299202, 6907865425103950, 7382820042598986] ++ suffix895
private def suffix878 : List ℕ := [5937327601952226] ++ suffix879
private def suffix877 : List ℕ := [8056832513858710] ++ suffix878
private def suffix876 : List ℕ := [7207760497609474] ++ suffix877
private def suffix620 : List ℕ := [0, 6653104109309606, 41854673449086974, 7101524750101598, 7593805403340182, 6582306305101046, 7083211286302278, 0, 1, 1, 21, 1, 21, 1, 7656153729526650, 8372334744145694, 7198653679266990, 1, 7708810728868282, 8143791971978138, 7418470956616250, 7884126847773814, 6328100041330190, 1, 1, 6899665800088394, 7259889060330878, 6415829303766046, 1, 15256820589063382, 772414479057154046, 122160137176821486, 1, 6944015054080522, 7392134677408942, 6416223812209346, 6837813430922766, 0, 1, 8811633406455406, 1, 1, 1, 305196194719096830, 1, 1, 0, 1, 21, 1, 21, 1, 6371670226100014, 1, 1122115714698371070, 1, 7013777629874946, 7523194909249022, 6274776866847862, 349101291058425854, 1, 5602148026510742, 1, 17, 1, 1369102049583058438, 1, 17, 1, 5505871285406726, 258133034373197822, 779130567788260518, 1315585430525194238, 0, 1, 1, 1, 1, 0, 21, 21, 21, 21, 21, 21, 21, 8038308028172810, 21, 21, 21, 21, 21, 21, 7453446081973074, 21, 7145497052769250, 21, 21, 21, 21, 7234071627114706, 7567996718885474, 6908590507903266, 7242451183561450, 13, 7655932022016314, 21, 21, 0, 8187369640578094, 1, 21, 21, 1, 8451329195748266, 54040895155068374, 8266422322572358, 1, 21, 8662229554777010, 21, 8512532840246302, 7813708022119702, 1, 7831446228990802, 21, 1, 8020544529022086, 8732323730243526, 7708077202656614, 1, 7976684491033242, 8416085465021542, 7752272550603522, 8187189595512054, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6723155948481750, 21, 5984052579741334, 21, 21, 21, 21, 21, 6793738921438154, 21, 6010689334250846, 21, 21, 21, 21, 0, 1, 1, 21, 1, 21, 1, 8072633440259398, 1, 7821420836876070, 1, 21, 8380351010729166, 21, 8256802082237942, 1, 1, 21, 1, 21, 1, 7294334606135030, 1, 538006057504903166, 1, 7488243856984986, 7958216458485230, 7118576231632022, 7654270489722806, 464670715057700862, 986295949260754854, 6345623977385366, 5434970891226758, 914468216780230478, 0, 1, 1, 1, 1389081710242570094, 1, 1739746351081955326, 1, 5, 2738274579670638374, 0, 1, 17, 1, 17, 1, 17, 1, 1, 17, 1666339184053579342, 17, 17, 17, 17, 17, 17, 0, 1, 1, 1, 1, 0, 13, 6776504143248454, 5976386180311810, 6266253690281254, 7128270345411218, 21, 6811559599708930, 13, 6724087997831970, 5836052083812730, 6143468788177922, 13, 7137298119502202, 13, 6794199086385626, 13, 644815079413390266, 806214701780412810, 950461410604071974, 13, 13, 23656928970783386, 250067717644623654, 4925226787589606, 393144232649367550] ++ suffix876
private def suffix603 : List ℕ := [0, 21, 6248754422091070, 5426148085673574, 21, 21, 5721684223503218, 6073321575959766, 5136323105844758, 21, 21, 166800310563876542, 17, 914389052036115494, 17, 41517557539998418, 121605778609417090] ++ suffix620
private def suffix583 : List ℕ := [0, 7907341613735398, 7269178361626118, 7559157709310998, 8117533588913502, 503264060793019566, 1089254709878857110, 7313759120043558, 485490704437854206, 8320860763527986, 5, 7656249211784058, 8399278452514110, 591752509287046814, 1551476874964777874, 1199439640206597382, 1794687988194614710, 13, 313101327360498610, 1061287318888913966] ++ suffix603
private def suffix570 : List ℕ := [0, 13, 13, 6820715090611366, 21, 13, 13, 6715771138657302, 13, 384033021651393854, 13, 13, 13] ++ suffix583
private def suffix569 : List ℕ := [6978250774899902] ++ suffix570
private def suffix568 : List ℕ := [6002463900880790] ++ suffix569
private def suffix567 : List ℕ := [5611080527171342] ++ suffix568
private def suffix566 : List ℕ := [331265035718369022] ++ suffix567
private def suffix565 : List ℕ := [6319792869867334] ++ suffix566
private def suffix561 : List ℕ := [0, 21, 21, 21] ++ suffix565
private def suffix560 : List ℕ := [21] ++ suffix561
private def suffix559 : List ℕ := [7840550335605782] ++ suffix560
private def suffix541 : List ℕ := [0, 21, 21, 21, 7312398358564206, 6863428356705894, 21, 21, 21, 21, 7479755270245782, 8222423490908094, 6995532172684974, 376931897179549694, 21, 8081815786802350, 21, 7751524405136702] ++ suffix559
private def suffix534 : List ℕ := [0, 21, 21, 7040255801101390, 6538650958220582, 21, 21] ++ suffix541
private def suffix522 : List ℕ := [0, 8223041899383974, 8161818016001238, 7708505886182654, 21, 8213972374383750, 8522937704754398, 7933127487745294, 8759586141327142, 8460979416730386, 7959271696018250, 8513184878431342] ++ suffix534
private def suffix516 : List ℕ := [0, 7726488847117266, 21, 7916093588704106, 7453929690516426, 21] ++ suffix522
private def suffix515 : List ℕ := [21] ++ suffix516
private def suffix514 : List ℕ := [6810969726733662] ++ suffix515
private def suffix513 : List ℕ := [6538419650325830] ++ suffix514
private def suffix512 : List ℕ := [7365746062912918] ++ suffix513
private def suffix511 : List ℕ := [6969827404934470] ++ suffix512
private def suffix510 : List ℕ := [0] ++ suffix511
private def suffix507 : List ℕ := [0, 13, 4969369405386166] ++ suffix510
private def suffix499 : List ℕ := [0, 0, 7577384552144358, 385871402681839022, 674598757987999166, 1362457631348415510, 1624246737268907010, 0] ++ suffix507
private def suffix384 : List ℕ := [1685802009893686750, 0, 457005407380467278, 6865295580262166, 1159672450172931302, 853489299744411014, 1217445242027961678, 13, 13, 13, 0, 691430082540219806, 304349213147319918, 9, 1006857969047489870, 1272930840847035622, 1199984997529206118, 1686241815106325542, 1632242600168680518, 1776859165546200134, 0, 6047087131201526, 401743042952376318, 6433608900365998, 5905435540893510, 492638345200095086, 6407863855714206, 14904194551648254, 824774455461555998, 464679999402217382, 17, 1234804331167731214, 1077275101383994798, 815160059484368678, 0, 6179243081814014, 1, 6556960235073214, 6979284213608270, 5958276448030510, 1, 817117205947887246, 807379338586157054, 96708640494391214, 601533667576975062, 96127265811337214, 0, 493551889039175630, 961292218976301054, 969215098970574478, 645215410661306110, 500154213299507198, 1388137824554503710, 1387116971294068622, 0, 13, 644955925708115486, 1, 13, 322126117778333102, 5897743455022462, 6214342514413326, 1677155450536709222, 1289049836659911758, 1514335370607603214, 13, 13, 13, 753732809501068582, 1130957658318110198, 17, 13, 13, 1765903632506039282, 0, 1, 2127259656326401742, 1290778268408831406, 898296537561763838, 1, 2226348315514354814, 2144311554018655830, 0, 5083976119357086, 104470756181577726, 1, 1576356476453687294, 581571279306992846, 518591252793847614, 1094382737939099414, 17, 17, 17, 17, 17, 0, 1, 1, 1163251636045377534, 1, 1639906741886480382, 2287836648292544070, 1, 17, 0, 0, 0, 275377542262816766, 545866215515553790, 933548827023212542, 1360094502436220510, 1675345866391424838, 0, 2280892887141801254, 2218502199921859378] ++ suffix499
private def suffix369 : List ℕ := [1181891433097546918, 0, 0, 0, 0, 0, 0, 4607532614438561690, 4607691012773635922, 4607884955356113298, 0, 4607867183834342874, 0, 13, 1957548507721087530] ++ suffix384
private def suffix258 : List ℕ := [0, 4518403458606344882, 0, 0, 21, 4608723033561794930, 4608678422290450602, 4608862891177748682, 4609276375933708402, 4609408008217241738, 0, 0, 4608270791505820578, 4607997185245891146, 4607980795809175770, 4499102223101242026, 4373002249796127170, 0, 0, 21, 21, 21, 21, 21, 21, 4610008253903764022, 4608478143451109282, 4608306731113637786, 4608139329961396426, 4608130774134933690, 4608210128357132234, 4608166267945764762, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608609940012127818, 21, 4607848544003491922, 4607848689973594178, 4607849068022843162, 4607840357770454794, 21, 21, 21, 21, 4608582794071713874, 21, 21, 21, 0, 21, 21, 21, 4607752379211810858, 21, 4045546057919109358, 0, 4608007896064091522, 21, 0, 3600367453655274994, 13] ++ suffix369
private def suffix257 : List ℕ := [3545176977293974058] ++ suffix258
private def suffix255 : List ℕ := [5, 4518960099443611418] ++ suffix257
private def suffix211 : List ℕ := [0, 4609100721660000466, 0, 4608881759077013498, 21, 4609540916709090666, 4609786954053362818, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608846815432984002, 21, 21, 21, 0, 21] ++ suffix255
private def suffix37 : List ℕ := [0, 3790447596256471274, 4609320194019310202, 13, 3898692317431875618, 13, 3970011039396473162, 0, 0, 13, 13, 13, 4448219431987283978, 13, 13, 13, 0, 21, 21, 21, 21, 13, 21, 21, 4609522873442428802, 4609786404163315466, 4222309375007582370, 3790227693663053954, 0, 13, 21, 21, 21, 13, 21, 21, 4609346676452837498, 0, 13, 13, 13, 4169040235656398666, 13, 13, 13, 13, 13, 13, 13, 3943921827039954554, 13, 13, 13, 13, 17, 13, 13, 13, 13, 4097338883192997554, 13, 13, 13, 0, 4241159401733654282, 21, 4610507373748938178, 21, 13, 21, 21, 21, 4088124975425775122, 4610784510092297214, 4457494911903868042, 21, 13, 13, 13, 21, 4439665230605322050, 21, 21, 21, 13, 21, 4232613997060662850, 4611127686141183122, 4565906758075229442, 21, 13, 4322386922156254914, 13, 21, 0, 4223188984920987594, 4610375647671698930, 13, 4483940365884991322, 4609988619955771290, 21, 3880924209409804010, 4592545726706902146, 13, 13, 4492921177531295402, 4609909660975842586, 17, 21, 17, 13, 13, 21, 0, 21, 21, 21, 21, 21, 21, 4610507786409698070, 1, 21, 21, 21, 21, 17, 21, 21, 17, 21, 21, 21, 13, 3700358011154622458, 0, 13, 13, 21, 21, 13, 13, 13, 21, 13, 13, 13, 13, 13, 13, 13, 13, 21, 21, 13, 13, 13, 21, 13, 13, 13, 4456531740204148578, 3791006147610183498, 3953426004862895634, 4610322853875017290, 4610551337520358706, 13, 3799621920599984042, 4609803798244575098, 4447814811801036602, 0, 3809794601735914462, 21, 21] ++ suffix211
private def suffix0 : List ℕ := [0, 13, 0, 0, 13, 3926004184480507954, 2382030374100384090, 2940319247751116770, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 4079073794611611850, 4088028217941215210, 4610626248491501194, 3817966171428337642, 3898973790724155146, 4610828429799077122, 13, 4322659600670599202, 9, 4070572370889967410, 9, 3039415182597621842, 3584861064269936354, 0, 3521670455976219898] ++ suffix37

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_4.v).add v.v) T1_0 T2_4 v L4 L5

private noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_0.v).add v.v) T1_0 T2_4 T3_0 v L5

private theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by decide +kernel

private theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by decide +kernel

private theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix0 := by decide +kernel

private theorem ok_root_0_3 : run_root_0 T4_3 suffix0 = some suffix0 := by decide +kernel

private theorem ok_root_0_4 : run_root_0 T4_4 suffix0 = some suffix37 := by decide +kernel

private theorem ok_root_0_5 : run_root_0 T4_5 suffix37 = some suffix211 := by decide +kernel

private theorem ok_root_0_6 : run_root_0 T4_6 suffix211 = some suffix255 := by decide +kernel

private theorem ok_root_0_7 : run_root_0 T4_7 suffix255 = some suffix257 := by decide +kernel

private theorem ok_root_0_8 : run_root_0 T4_8 suffix257 = some suffix257 := by decide +kernel

private theorem ok_root_0_9 : run_root_0 T4_9 suffix257 = some suffix258 := by decide +kernel

private theorem ok_root_0_10 : run_root_0 T4_10 suffix258 = some suffix258 := by decide +kernel

private theorem ok_root_0_11 : run_root_0 T4_11 suffix258 = some suffix258 := by decide +kernel

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix258 := by
  have h12 : allH [] run_root_0 suffix258 = some suffix258 := rfl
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

private theorem ok_root_1 : run_root T3_1 suffix258 = some suffix369 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix369 = some suffix384 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix384 = some suffix499 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_4.v).add v.v) T1_0 T2_4 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix499 = some suffix507 := by decide +kernel

private noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_4.v).add T4_1.v).add v.v) T1_0 T2_4 T3_4 T4_1 v

private theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_4 : run_root_4_1 T5_4 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_5 : run_root_4_1 T5_5 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix507 = some suffix507 := by decide +kernel

private theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix507 = some suffix510 := by decide +kernel

private theorem ok_root_4_1_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.l T4_1.l T5_10.l suffix511 = some suffix512 := by decide +kernel

private theorem ok_root_4_1_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.l T4_1.l T5_10.r suffix512 = some suffix513 := by decide +kernel

private theorem ok_root_4_1_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.l T4_1.r T5_10.l suffix513 = some suffix514 := by decide +kernel

private theorem ok_root_4_1_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.l T4_1.r T5_10.r suffix514 = some suffix515 := by decide +kernel

private theorem ok_root_4_1_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.r T4_1.l T5_10.l suffix515 = some suffix515 := by decide +kernel

private theorem ok_root_4_1_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.r T4_1.l T5_10.r suffix515 = some suffix515 := by decide +kernel

private theorem ok_root_4_1_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.l T3_4.r T4_1.r T5_10.l suffix515 = some suffix515 := by decide +kernel

private theorem ok_root_4_1_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.l T3_4.r T4_1.r T5_10.r suffix515 = some suffix516 := by decide +kernel

private theorem ok_root_4_1_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.l T4_1.l T5_10.l suffix516 = some suffix522 := by decide +kernel

private theorem ok_root_4_1_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.l T4_1.l T5_10.r suffix522 = some suffix534 := by decide +kernel

private theorem ok_root_4_1_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.l T4_1.r T5_10.l suffix534 = some suffix541 := by decide +kernel

private theorem ok_root_4_1_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.l T4_1.r T5_10.r suffix541 = some suffix559 := by decide +kernel

private theorem ok_root_4_1_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.r T4_1.l T5_10.l suffix559 = some suffix559 := by decide +kernel

private theorem ok_root_4_1_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.r T4_1.l T5_10.r suffix559 = some suffix560 := by decide +kernel

private theorem ok_root_4_1_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_4.r T3_4.r T4_1.r T5_10.l suffix560 = some suffix561 := by decide +kernel

private theorem ok_root_4_1_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_4.r T3_4.r T4_1.r T5_10.r suffix561 = some suffix565 := by decide +kernel

private theorem ok_root_4_1_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.l T4_1.l T5_10.l suffix565 = some suffix566 := by decide +kernel

private theorem ok_root_4_1_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.l T4_1.l T5_10.r suffix566 = some suffix567 := by decide +kernel

private theorem ok_root_4_1_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.l T4_1.r T5_10.l suffix567 = some suffix568 := by decide +kernel

private theorem ok_root_4_1_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.l T4_1.r T5_10.r suffix568 = some suffix569 := by decide +kernel

private theorem ok_root_4_1_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.r T4_1.l T5_10.l suffix569 = some suffix569 := by decide +kernel

private theorem ok_root_4_1_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.r T4_1.l T5_10.r suffix569 = some suffix569 := by decide +kernel

private theorem ok_root_4_1_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.l T3_4.r T4_1.r T5_10.l suffix569 = some suffix569 := by decide +kernel

private theorem ok_root_4_1_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.l T3_4.r T4_1.r T5_10.r suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_4_1_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.l T4_1.l T5_10.l suffix570 = some suffix583 := by decide +kernel

private theorem ok_root_4_1_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.l T4_1.l T5_10.r suffix583 = some suffix603 := by decide +kernel

private theorem ok_root_4_1_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.l T4_1.r T5_10.l suffix603 = some suffix620 := by decide +kernel

private theorem ok_root_4_1_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.l T4_1.r T5_10.r suffix620 = some suffix876 := by decide +kernel

private theorem ok_root_4_1_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.r T4_1.l T5_10.l suffix876 = some suffix877 := by decide +kernel

private theorem ok_root_4_1_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.r T4_1.l T5_10.r suffix877 = some suffix878 := by decide +kernel

private theorem ok_root_4_1_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_4.r T3_4.r T4_1.r T5_10.l suffix878 = some suffix879 := by decide +kernel

private theorem ok_root_4_1_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_4.r T3_4.r T4_1.r T5_10.r suffix879 = some suffix895 := by decide +kernel

private theorem ok_root_4_1_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_4.v).add T4_1.v).add T5_10.v) T1_0 T2_4 T3_4 T4_1 T5_10 suffix510 = some suffix895 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_4 T3_4 T4_1 T5_10 suffix511 = some suffix895
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix565)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix516)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix513)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix512)
            · exact ok_root_4_1_10_b0
            · exact ok_root_4_1_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix514)
            · exact ok_root_4_1_10_b2
            · exact ok_root_4_1_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
            · exact ok_root_4_1_10_b4
            · exact ok_root_4_1_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
            · exact ok_root_4_1_10_b6
            · exact ok_root_4_1_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix534)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
            · exact ok_root_4_1_10_b8
            · exact ok_root_4_1_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix541)
            · exact ok_root_4_1_10_b10
            · exact ok_root_4_1_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix560)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
            · exact ok_root_4_1_10_b12
            · exact ok_root_4_1_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix561)
            · exact ok_root_4_1_10_b14
            · exact ok_root_4_1_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_4_1_10_b16
            · exact ok_root_4_1_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix568)
            · exact ok_root_4_1_10_b18
            · exact ok_root_4_1_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
            · exact ok_root_4_1_10_b20
            · exact ok_root_4_1_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
            · exact ok_root_4_1_10_b22
            · exact ok_root_4_1_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix876)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix603)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix583)
            · exact ok_root_4_1_10_b24
            · exact ok_root_4_1_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix620)
            · exact ok_root_4_1_10_b26
            · exact ok_root_4_1_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix878)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix877)
            · exact ok_root_4_1_10_b28
            · exact ok_root_4_1_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix879)
            · exact ok_root_4_1_10_b30
            · exact ok_root_4_1_10_b31

private theorem ok_root_4_1_11 : run_root_4_1 T5_11 suffix895 = some suffix917 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix507 = some suffix917 := by
  have h12 : allH [] run_root_4_1 suffix917 = some suffix917 := rfl
  have h11 := prepend (f := run_root_4_1) ok_root_4_1_11 h12
  have h10 := prepend (f := run_root_4_1) ok_root_4_1_10 h11
  have h9 := prepend (f := run_root_4_1) ok_root_4_1_9 h10
  have h8 := prepend (f := run_root_4_1) ok_root_4_1_8 h9
  have h7 := prepend (f := run_root_4_1) ok_root_4_1_7 h8
  have h6 := prepend (f := run_root_4_1) ok_root_4_1_6 h7
  have h5 := prepend (f := run_root_4_1) ok_root_4_1_5 h6
  have h4 := prepend (f := run_root_4_1) ok_root_4_1_4 h5
  have h3 := prepend (f := run_root_4_1) ok_root_4_1_3 h4
  have h2 := prepend (f := run_root_4_1) ok_root_4_1_2 h3
  have h1 := prepend (f := run_root_4_1) ok_root_4_1_1 h2
  have h0 := prepend (f := run_root_4_1) ok_root_4_1_0 h1
  exact h0

private theorem ok_root_4_2 : run_root_4 T4_2 suffix917 = some suffix989 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix989 = some suffix991 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix991 = some suffix992 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix499 = some suffix992 := by
  have h12 : allH [] run_root_4 suffix992 = some suffix992 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

private theorem ok_root_5 : run_root T3_5 suffix992 = some suffix1020 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix1020 = some suffix1033 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix1033 = some suffix1034 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix1034 = some suffix1034 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1034 = some suffix1034 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix1034 = some suffix1044 := by decide +kernel

private noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_11.v).add v.v) T1_0 T2_4 T3_11 v L5

private theorem ok_root_11_0 : run_root_11 T4_0 suffix1044 = some suffix1044 := by decide +kernel

private theorem ok_root_11_1 : run_root_11 T4_1 suffix1044 = some suffix1044 := by decide +kernel

private theorem ok_root_11_2 : run_root_11 T4_2 suffix1044 = some suffix1044 := by decide +kernel

private theorem ok_root_11_3 : run_root_11 T4_3 suffix1044 = some suffix1054 := by decide +kernel

private noncomputable def run_root_11_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_11.v).add T4_4.v).add v.v) T1_0 T2_4 T3_11 T4_4 v

private theorem ok_root_11_4_0 : run_root_11_4 T5_0 suffix1054 = some suffix1054 := by decide +kernel

private theorem ok_root_11_4_1 : run_root_11_4 T5_1 suffix1054 = some suffix1054 := by decide +kernel

private theorem ok_root_11_4_2 : run_root_11_4 T5_2 suffix1054 = some suffix1054 := by decide +kernel

private theorem ok_root_11_4_3 : run_root_11_4 T5_3 suffix1054 = some suffix1054 := by decide +kernel

private theorem ok_root_11_4_4 : run_root_11_4 T5_4 suffix1054 = some suffix1062 := by decide +kernel

private theorem ok_root_11_4_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.l T4_4.l T5_5.l suffix1063 = some suffix1072 := by decide +kernel

private theorem ok_root_11_4_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.l T4_4.l T5_5.r suffix1072 = some suffix1075 := by decide +kernel

private theorem ok_root_11_4_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.l T4_4.r T5_5.l suffix1075 = some suffix1080 := by decide +kernel

private theorem ok_root_11_4_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.l T4_4.r T5_5.r suffix1080 = some suffix1083 := by decide +kernel

private theorem ok_root_11_4_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.r T4_4.l T5_5.l suffix1083 = some suffix1087 := by decide +kernel

private theorem ok_root_11_4_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.r T4_4.l T5_5.r suffix1087 = some suffix1089 := by decide +kernel

private theorem ok_root_11_4_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.r T4_4.r T5_5.l suffix1089 = some suffix1099 := by decide +kernel

private theorem ok_root_11_4_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.r T4_4.r T5_5.r suffix1099 = some suffix1107 := by decide +kernel

private theorem ok_root_11_4_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.l T4_4.l T5_5.l suffix1107 = some suffix1189 := by decide +kernel

private theorem ok_root_11_4_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.l T4_4.l T5_5.r suffix1189 = some suffix1202 := by decide +kernel

private theorem ok_root_11_4_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.l T4_4.r T5_5.l suffix1202 = some suffix1265 := by decide +kernel

private theorem ok_root_11_4_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.l T4_4.r T5_5.r suffix1265 = some suffix1277 := by decide +kernel

private theorem ok_root_11_4_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.r T4_4.l T5_5.l suffix1277 = some suffix1353 := by decide +kernel

private theorem ok_root_11_4_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.r T4_4.l T5_5.r suffix1353 = some suffix1385 := by decide +kernel

private theorem ok_root_11_4_5_b14_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l suffix1386 = some suffix1387 := by decide +kernel

private theorem ok_root_11_4_5_b14_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r suffix1387 = some suffix1420 := by decide +kernel

private theorem ok_root_11_4_5_b14_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l suffix1420 = some suffix1421 := by decide +kernel

private theorem ok_root_11_4_5_b14_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r suffix1421 = some suffix1452 := by decide +kernel

private theorem ok_root_11_4_5_b14_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_11_4_5_b14_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r suffix1453 = some suffix1477 := by decide +kernel

private theorem ok_root_11_4_5_b14_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l suffix1477 = some suffix1478 := by decide +kernel

private theorem ok_root_11_4_5_b14_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r suffix1478 = some suffix1511 := by decide +kernel

private theorem ok_root_11_4_5_b14_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l suffix1511 = some suffix1512 := by decide +kernel

private theorem ok_root_11_4_5_b14_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r suffix1512 = some suffix1545 := by decide +kernel

private theorem ok_root_11_4_5_b14_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l suffix1545 = some suffix1546 := by decide +kernel

private theorem ok_root_11_4_5_b14_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r suffix1546 = some suffix1578 := by decide +kernel

private theorem ok_root_11_4_5_b14_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l suffix1578 = some suffix1579 := by decide +kernel

private theorem ok_root_11_4_5_b14_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r suffix1579 = some suffix1611 := by decide +kernel

private theorem ok_root_11_4_5_b14_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l suffix1611 = some suffix1612 := by decide +kernel

private theorem ok_root_11_4_5_b14_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r suffix1612 = some suffix1645 := by decide +kernel

private theorem ok_root_11_4_5_b14_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l suffix1645 = some suffix1646 := by decide +kernel

private theorem ok_root_11_4_5_b14_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r suffix1646 = some suffix1647 := by decide +kernel

private theorem ok_root_11_4_5_b14_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l suffix1647 = some suffix1648 := by decide +kernel

private theorem ok_root_11_4_5_b14_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r suffix1648 = some suffix1649 := by decide +kernel

private theorem ok_root_11_4_5_b14_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l suffix1649 = some suffix1649 := by decide +kernel

private theorem ok_root_11_4_5_b14_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r suffix1649 = some suffix1650 := by decide +kernel

private theorem ok_root_11_4_5_b14_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l suffix1650 = some suffix1651 := by decide +kernel

private theorem ok_root_11_4_5_b14_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r suffix1651 = some suffix1652 := by decide +kernel

private theorem ok_root_11_4_5_b14_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l suffix1652 = some suffix1653 := by decide +kernel

private theorem ok_root_11_4_5_b14_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r suffix1653 = some suffix1654 := by decide +kernel

private theorem ok_root_11_4_5_b14_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l suffix1654 = some suffix1655 := by decide +kernel

private theorem ok_root_11_4_5_b14_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r suffix1655 = some suffix1656 := by decide +kernel

private theorem ok_root_11_4_5_b14_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l suffix1656 = some suffix1657 := by decide +kernel

private theorem ok_root_11_4_5_b14_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r suffix1657 = some suffix1658 := by decide +kernel

private theorem ok_root_11_4_5_b14_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l suffix1658 = some suffix1659 := by decide +kernel

private theorem ok_root_11_4_5_b14_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r suffix1659 = some suffix1660 := by decide +kernel

private theorem ok_root_11_4_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.r T4_4.r T5_5.l suffix1385 = some suffix1660 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.l T2_4.r T3_11.r T4_4.r T5_5.l suffix1386 = some suffix1660
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1645)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1511)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1452)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1420)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1387)
            · exact ok_root_11_4_5_b14_b0
            · exact ok_root_11_4_5_b14_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1421)
            · exact ok_root_11_4_5_b14_b2
            · exact ok_root_11_4_5_b14_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1477)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1453)
            · exact ok_root_11_4_5_b14_b4
            · exact ok_root_11_4_5_b14_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1478)
            · exact ok_root_11_4_5_b14_b6
            · exact ok_root_11_4_5_b14_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1578)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1545)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1512)
            · exact ok_root_11_4_5_b14_b8
            · exact ok_root_11_4_5_b14_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1546)
            · exact ok_root_11_4_5_b14_b10
            · exact ok_root_11_4_5_b14_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1611)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1579)
            · exact ok_root_11_4_5_b14_b12
            · exact ok_root_11_4_5_b14_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1612)
            · exact ok_root_11_4_5_b14_b14
            · exact ok_root_11_4_5_b14_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1652)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1649)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1647)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1646)
            · exact ok_root_11_4_5_b14_b16
            · exact ok_root_11_4_5_b14_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1648)
            · exact ok_root_11_4_5_b14_b18
            · exact ok_root_11_4_5_b14_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1650)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1649)
            · exact ok_root_11_4_5_b14_b20
            · exact ok_root_11_4_5_b14_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1651)
            · exact ok_root_11_4_5_b14_b22
            · exact ok_root_11_4_5_b14_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1656)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1654)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1653)
            · exact ok_root_11_4_5_b14_b24
            · exact ok_root_11_4_5_b14_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1655)
            · exact ok_root_11_4_5_b14_b26
            · exact ok_root_11_4_5_b14_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1657)
            · exact ok_root_11_4_5_b14_b28
            · exact ok_root_11_4_5_b14_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1659)
            · exact ok_root_11_4_5_b14_b30
            · exact ok_root_11_4_5_b14_b31

private theorem ok_root_11_4_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.r T4_4.r T5_5.r suffix1660 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.l T4_4.l T5_5.l suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.l T4_4.l T5_5.r suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.l T4_4.r T5_5.l suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.l T4_4.r T5_5.r suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.r T4_4.l T5_5.l suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.r T4_4.l T5_5.r suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.r T4_4.r T5_5.l suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.r T4_4.r T5_5.r suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_11_4_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.l T4_4.l T5_5.l suffix1801 = some suffix1802 := by decide +kernel

private theorem ok_root_11_4_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.l T4_4.l T5_5.r suffix1802 = some suffix1802 := by decide +kernel

private theorem ok_root_11_4_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.l T4_4.r T5_5.l suffix1802 = some suffix1803 := by decide +kernel

private theorem ok_root_11_4_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.l T4_4.r T5_5.r suffix1803 = some suffix1804 := by decide +kernel

private theorem ok_root_11_4_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.r T4_4.l T5_5.l suffix1804 = some suffix1805 := by decide +kernel

private theorem ok_root_11_4_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.r T4_4.l T5_5.r suffix1805 = some suffix1805 := by decide +kernel

private theorem ok_root_11_4_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.r T4_4.r T5_5.l suffix1805 = some suffix1806 := by decide +kernel

private theorem ok_root_11_4_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.r T4_4.r T5_5.r suffix1806 = some suffix1807 := by decide +kernel

private theorem ok_root_11_4_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_11.v).add T4_4.v).add T5_5.v) T1_0 T2_4 T3_11 T4_4 T5_5 suffix1062 = some suffix1807 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_4 T3_11 T4_4 T5_5 suffix1063 = some suffix1807
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1107)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1083)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1075)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1072)
            · exact ok_root_11_4_5_b0
            · exact ok_root_11_4_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1080)
            · exact ok_root_11_4_5_b2
            · exact ok_root_11_4_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1089)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1087)
            · exact ok_root_11_4_5_b4
            · exact ok_root_11_4_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1099)
            · exact ok_root_11_4_5_b6
            · exact ok_root_11_4_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1277)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1202)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1189)
            · exact ok_root_11_4_5_b8
            · exact ok_root_11_4_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1265)
            · exact ok_root_11_4_5_b10
            · exact ok_root_11_4_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1385)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1353)
            · exact ok_root_11_4_5_b12
            · exact ok_root_11_4_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1660)
            · exact ok_root_11_4_5_b14
            · exact ok_root_11_4_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
            · exact ok_root_11_4_5_b16
            · exact ok_root_11_4_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
            · exact ok_root_11_4_5_b18
            · exact ok_root_11_4_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
            · exact ok_root_11_4_5_b20
            · exact ok_root_11_4_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1801)
            · exact ok_root_11_4_5_b22
            · exact ok_root_11_4_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1804)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1802)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1802)
            · exact ok_root_11_4_5_b24
            · exact ok_root_11_4_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1803)
            · exact ok_root_11_4_5_b26
            · exact ok_root_11_4_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1805)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1805)
            · exact ok_root_11_4_5_b28
            · exact ok_root_11_4_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1806)
            · exact ok_root_11_4_5_b30
            · exact ok_root_11_4_5_b31

private theorem ok_root_11_4_6 : run_root_11_4 T5_6 suffix1807 = some suffix1810 := by decide +kernel

private theorem ok_root_11_4_7 : run_root_11_4 T5_7 suffix1810 = some suffix1810 := by decide +kernel

private theorem ok_root_11_4_8 : run_root_11_4 T5_8 suffix1810 = some suffix1810 := by decide +kernel

private theorem ok_root_11_4_9 : run_root_11_4 T5_9 suffix1810 = some suffix1810 := by decide +kernel

private theorem ok_root_11_4_10 : run_root_11_4 T5_10 suffix1810 = some suffix1810 := by decide +kernel

private theorem ok_root_11_4_11 : run_root_11_4 T5_11 suffix1810 = some suffix1810 := by decide +kernel

private theorem ok_root_11_4 : run_root_11 T4_4 suffix1054 = some suffix1810 := by
  have h12 : allH [] run_root_11_4 suffix1810 = some suffix1810 := rfl
  have h11 := prepend (f := run_root_11_4) ok_root_11_4_11 h12
  have h10 := prepend (f := run_root_11_4) ok_root_11_4_10 h11
  have h9 := prepend (f := run_root_11_4) ok_root_11_4_9 h10
  have h8 := prepend (f := run_root_11_4) ok_root_11_4_8 h9
  have h7 := prepend (f := run_root_11_4) ok_root_11_4_7 h8
  have h6 := prepend (f := run_root_11_4) ok_root_11_4_6 h7
  have h5 := prepend (f := run_root_11_4) ok_root_11_4_5 h6
  have h4 := prepend (f := run_root_11_4) ok_root_11_4_4 h5
  have h3 := prepend (f := run_root_11_4) ok_root_11_4_3 h4
  have h2 := prepend (f := run_root_11_4) ok_root_11_4_2 h3
  have h1 := prepend (f := run_root_11_4) ok_root_11_4_1 h2
  have h0 := prepend (f := run_root_11_4) ok_root_11_4_0 h1
  exact h0

private theorem ok_root_11_5 : run_root_11 T4_5 suffix1810 = some suffix1873 := by decide +kernel

private theorem ok_root_11_6 : run_root_11 T4_6 suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_11_7 : run_root_11 T4_7 suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_11_8 : run_root_11 T4_8 suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_11_9 : run_root_11 T4_9 suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_11_10 : run_root_11 T4_10 suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_11_11 : run_root_11 T4_11 suffix1873 = some suffix1873 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix1044 = some suffix1873 := by
  have h12 : allH [] run_root_11 suffix1873 = some suffix1873 := rfl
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

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_4.v) T1_0 T2_4 L3 L4 L5 suffix0 = some suffix1873 := by
  have h12 : allH [] run_root suffix1873 = some suffix1873 := rfl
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
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_0 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab00_04
