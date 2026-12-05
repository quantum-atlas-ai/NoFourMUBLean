import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix1386 : List ℕ := []
private def suffix1384 : List ℕ := [1004812287695339518, 446994360673550334] ++ suffix1386
private def suffix1383 : List ℕ := [2891317947578934994] ++ suffix1384
private def suffix1381 : List ℕ := [2405158981224484870, 2621102433659380978] ++ suffix1383
private def suffix1358 : List ℕ := [0, 0, 4069160996416002314, 4205114104764962674, 0, 4194619275128908714, 4610059263107709338, 0, 0, 1909534007195394902, 2485995300010295854, 0, 2540407545661759510, 2883898392676770486, 2846282449861149706, 3652891937470801090, 3226251695199371270, 4051544470683029510, 4130345042434891782, 4609330627148911382, 0, 3769518904286677234, 21] ++ suffix1381
private def suffix1337 : List ℕ := [0, 2197764068466904358, 17, 2098684884927516342, 17, 0, 17, 2098684266956172462, 17, 17, 17, 17, 2891317758011911814, 17, 4607337371923015634, 17, 17, 17, 3008412224261144342, 3117149370676961278, 4607541153351736790] ++ suffix1358
private def suffix1333 : List ℕ := [0, 1, 1, 2369912635489279998] ++ suffix1337
private def suffix1313 : List ℕ := [0, 5, 5, 3922642871929059450, 5, 3190249406351808522, 5, 4609225203540078798, 5, 3787535367499700930, 3290084022201359082, 4608270895265940294, 4609963172768691562, 5, 5, 5, 4609182328282044754, 5, 21, 5] ++ suffix1333
private def suffix1306 : List ℕ := [0, 3215578207316804882, 2639117582823376394, 2945362649935619634, 4121302478453178374, 2918340518925035578, 21] ++ suffix1313
private def suffix1305 : List ℕ := [2586538490330094854] ++ suffix1306
private def suffix1304 : List ℕ := [2377909354290555770] ++ suffix1305
private def suffix1294 : List ℕ := [0, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ suffix1304
private def suffix1280 : List ℕ := [0, 5, 3324157515751084470, 13, 2469779883673342422, 1, 3298792662505832454, 2531031647628305334, 2792935455661560686, 3342285566508679174, 3617915054547632134, 13, 13, 4123259187923935238] ++ suffix1294
private def suffix1279 : List ℕ := [5] ++ suffix1280
private def suffix1274 : List ℕ := [0, 13, 5, 13, 13] ++ suffix1279
private def suffix1273 : List ℕ := [3464322239137061162] ++ suffix1274
private def suffix1272 : List ℕ := [5] ++ suffix1273
private def suffix1271 : List ℕ := [2431952035068889754] ++ suffix1272
private def suffix1270 : List ℕ := [5] ++ suffix1271
private def suffix1269 : List ℕ := [2918490888190079814] ++ suffix1270
private def suffix1268 : List ℕ := [5] ++ suffix1269
private def suffix1267 : List ℕ := [2080970890409318570] ++ suffix1268
private def suffix1241 : List ℕ := [0, 1963576863403673650, 2117978352249321818, 17, 2215874546849876754, 1513217115213728114, 1640658501837994738, 2585451242811573458, 2694843114946864738, 1891519242510281226, 1711374794669137238, 17, 2973120582995453762, 2639389572417255250, 5, 3563365397180097190, 17, 3099292393971653378, 2134714272063281458, 2371165067333868050, 3464198390476604110, 3501796405335495970, 2843, 2658221259514453262, 3652426027329864850, 4167334899617461714] ++ suffix1267
private def suffix1230 : List ℕ := [0, 17, 1765418783690205218, 17, 17, 17, 2134714184878065530, 17, 3098483943119897262, 17, 17] ++ suffix1241
private def suffix1197 : List ℕ := [0, 337778483555143502, 5, 1103389905252666374, 5, 17, 1, 17, 1148425527922319214, 40883998306938878, 357274362061545470, 544943851863207342, 419972785243168758, 526929512389029830, 1, 1179950994878950670, 860678944927498238, 5, 5, 1333073975907343702, 5, 1040339964339285998, 5, 1792440587175652542, 5, 536913215365185534, 5, 743340227871358806, 5, 905733257878343678, 1, 1396124128726601350, 1478476858483130366] ++ suffix1230
private def suffix1179 : List ℕ := [0, 17, 17, 17, 562958455571410294, 17, 1148426029508152050, 17, 17, 1031332885528620334, 1675347220328573490, 17, 13, 671177079628131926, 17, 1315059550392511322, 1139419164136771078, 17] ++ suffix1197
private def suffix1156 : List ℕ := [0, 5, 1883444292887938842, 5, 1397781253755606866, 5, 2262656516049077290, 1388013390023239730, 1623435674390821250, 2397184005680710762, 2515288545393612266, 5, 5, 5, 3262446622483686014, 5, 5, 2794670490051629782, 5, 1965120715292374874, 5, 3055333945031742158, 5] ++ suffix1179
private def suffix1127 : List ℕ := [0, 1729390245111637154, 1702975290438526250, 2477954473454953038, 17, 1819462023052887586, 2612341294317773454, 1369102480887637338, 1180452485490050530, 2107692433682571654, 2162632311183557286, 1684354205154543266, 1423145478981371650, 17, 2305929617227612870, 2080671308271846070, 2171807069996516318, 2973812150039560382, 17, 2296843884453012594, 3207229809962737830, 1657333235038217102, 1649293194284958826, 2603563338573651974, 2703552415270584518, 1981592020936476058, 1819462675795264914, 2765217944289870182, 2999879801208143974] ++ suffix1156
private def suffix1101 : List ℕ := [0, 5, 5, 5, 5, 5, 779632213142190946, 5, 5, 5, 204125819751439218, 5, 5576283724324518, 5, 5022259748666702, 5, 5, 5, 5, 5, 5, 5, 5, 5, 807608375222213806, 5] ++ suffix1127
private def suffix1070 : List ℕ := [0, 13, 4855434168183862, 1103390231545284546, 653206354681776338, 17, 418843379944320158, 17, 1094382920688077210, 13, 5330182140800102, 689059306135791770, 22746696326285858, 13, 4661927877586334, 1139418967742974266, 617001626248391346, 13, 13, 5, 13, 653356196103957742, 1612296963060213818, 1279030926324877706, 13, 13, 554848751132244378, 13, 13, 1279030856587389202, 860451410378492618] ++ suffix1101
private def suffix1069 : List ℕ := [2549044917721438778] ++ suffix1070
private def suffix1068 : List ℕ := [17] ++ suffix1069
private def suffix1067 : List ℕ := [1864498182038904078] ++ suffix1068
private def suffix1066 : List ℕ := [1900526952865532530] ++ suffix1067
private def suffix1065 : List ℕ := [2234576067111499730] ++ suffix1066
private def suffix1064 : List ℕ := [2017620870504678930] ++ suffix1065
private def suffix1063 : List ℕ := [1468735921472936826] ++ suffix1064
private def suffix1062 : List ℕ := [1468181904658573642] ++ suffix1063
private def suffix1061 : List ℕ := [0] ++ suffix1062
private def suffix1053 : List ℕ := [0, 1648325665996433434, 1297045195579434986, 1774426593102898434, 17, 17, 13, 2423103724154307102] ++ suffix1061
private def suffix1041 : List ℕ := [0, 995304123996957610, 5, 1549246345005034510, 1315059336527494950, 518213023284104162, 248568757713116822, 1179951484538326254, 914573341145759742, 5, 5, 1919979666161016646] ++ suffix1053
private def suffix1038 : List ℕ := [0, 13, 13] ++ suffix1041
private def suffix1037 : List ℕ := [2476987339920395026] ++ suffix1038
private def suffix1036 : List ℕ := [2233793002933275710] ++ suffix1037
private def suffix1035 : List ℕ := [2305851194746812914] ++ suffix1036
private def suffix1034 : List ℕ := [1873505647615106086] ++ suffix1035
private def suffix1033 : List ℕ := [1927548507789134346] ++ suffix1034
private def suffix1028 : List ℕ := [0, 17, 17, 1693360781394799990, 17] ++ suffix1033
private def suffix1027 : List ℕ := [1963576913596927206] ++ suffix1028
private def suffix1007 : List ℕ := [0, 17, 671044547175885314, 58555032791403606, 1130411425800726586, 17, 941259944879795390, 1252008856165001634, 905231814334618602, 1675347032318863218, 17, 1513217179142974550, 743102338832402874, 220851960000945246, 1270023220541663026, 1162402636319967506, 1396123786027264690, 1085375317638819126, 17, 1702367947132676890] ++ suffix1027
private def suffix1002 : List ℕ := [0, 17, 17, 1130411760371984522, 17] ++ suffix1007
private def suffix985 : List ℕ := [0, 806152527280950058, 1, 211677634250107746, 4969242220244166, 17, 1, 472886446896164022, 860195860290038594, 346785761028849142, 1, 17, 1103389879222660534, 220685039646239666, 5039851549146502, 1013318032348335126, 526929358839090902] ++ suffix1002
private def suffix984 : List ℕ := [1450167144856570418] ++ suffix985
private def suffix983 : List ℕ := [17] ++ suffix984
private def suffix982 : List ℕ := [1927548593834953330] ++ suffix983
private def suffix981 : List ℕ := [1585275082309421986] ++ suffix982
private def suffix980 : List ℕ := [17] ++ suffix981
private def suffix979 : List ℕ := [0] ++ suffix980
private def suffix978 : List ℕ := [0] ++ suffix979
private def suffix977 : List ℕ := [2660255428214177790] ++ suffix978
private def suffix915 : List ℕ := [0, 1450527587649462038, 1891519199618100902, 1086087694007672822, 0, 1396413469586276350, 681436465854422542, 1095182261495980030, 1829188857254772566, 1918944962201755646, 1, 0, 1828468366945316854, 1, 1, 2378310879060234238, 1, 2677276057132777470, 5, 5, 2495397339359928318, 1, 3089872086571687702, 2073426698065419582, 0, 5, 5, 5, 5, 1929214486829342342, 5, 2704061582702288038, 5, 5, 5, 0, 1, 1, 1, 1, 1, 1, 0, 2405509609499803646, 2316022290389254142, 1, 3270757975484465150, 3335258939460689886, 1, 1, 3360517555702140926, 3460954867693985790, 5, 3118612932624129878, 5, 3970109131439742334, 5, 3316322440070373374, 1, 4392848867403194366, 4276968382299021310, 3263298437117910990] ++ suffix977
private def suffix908 : List ℕ := [0, 2678217479670472494, 0, 1585274833029892890, 1261015917770599582, 1, 571965544300989830] ++ suffix915
private def suffix906 : List ℕ := [6204529621266254, 6661462854020318] ++ suffix908
private def suffix793 : List ℕ := [1200098090204273710, 0, 0, 788138257905494642, 0, 1974866742496729362, 0, 653030509838059202, 17, 5066300026635810, 365178597590074102, 761116797413271434, 1170944389240456522, 0, 392208991597045546, 1004839278298866802, 1157433478797265170, 806285070574549658, 1531232325153384234, 1351264605943183418, 5585192095999706, 6038139279378370, 239605573596079038, 141058545462977746, 283858717498107986, 104251294177470946, 0, 328771517148333754, 17, 157634722425308714, 4890472688895698, 175684365922944006, 17, 409836112495200226, 869203076994205154, 797145740712912250, 473027494352635354, 1022325550173251426, 1432153013327578354, 265817930651739466, 22957802509444586, 689059513033134686, 446181801370247862, 878210404720502442, 436857890723448618, 17, 959275275850998898, 0, 4696915843254506, 428536692737533666, 607994677049133146, 734904277692717546, 1279241749819819370, 5488538495518474, 518898733016957978, 67844265352087626, 95604357097962002, 752479026171372866, 1288037979919861898, 5, 1738398071589979538, 1901222687238346442, 5712830185522690, 528174599563813230, 519783126911861486, 0, 509988677054036418, 0, 770581729099228354, 1157433796826383970, 1657333269817098990, 329536828612977890, 1, 824880011409858774, 13, 734385805776291386, 1459174894249919102, 1216139024879043150, 1, 1928429036680413190, 0, 5, 986666550382524282, 5, 1721043122635752446, 122850633149941234, 924666910767481478, 527686416190457722, 519448609087871378, 1198784093103948662, 1451948200176383450, 5, 1, 1253526817840174690, 5, 2019244308221988958, 5, 0, 0, 0, 1298430228584759302, 1441503509478252550, 0, 1, 2100026784029843462, 0, 2136037817650847750, 1, 1920155382478827526, 2305851159320760758, 1964324851980169294, 2495001626754184298, 682008842157956558] ++ suffix906
private def suffix783 : List ℕ := [0, 39753940623615654, 0, 0, 2380199040750723078, 0, 3681614636789633030, 1812297479504531462, 2323874336944943118, 2982864148632705354] ++ suffix793
private def suffix763 : List ℕ := [2891317552140453762, 0, 17, 17, 0, 17, 17, 0, 3161535088652462434, 4607787874341984562, 3752970660373076610, 3634412834576885866, 4607708812600981578, 13, 3170542038883182890, 0, 0, 1882512923404724570, 2855290064548620490, 0] ++ suffix783
private def suffix678 : List ℕ := [2621765581023473954, 0, 3260613997097427830, 0, 17, 17, 17, 17, 17, 17, 3886613593723832010, 3053448169374868866, 0, 0, 1675347684580107262, 1963577845078234186, 2585074379183334342, 17, 17, 0, 17, 17, 17, 17, 17, 17, 0, 0, 13, 3833644641558192134, 3580370300390589038, 4336992604682706950, 3527862219579835506, 4329643691293012502, 4609023931813957806, 4257955368648317042, 0, 13, 2900326421977105850, 3490297964849087586, 13, 3743582003975632250, 2440959131345913698, 2963376705468098186, 13, 13, 3197564022893552810, 3625406030719910726, 13, 13, 13, 3224585440662930842, 13, 13, 3280472049914482782, 2398492254307632794, 4086421407213296066, 3751507008694052266, 0, 0, 1974736058442842118, 13, 0, 13, 3635090991359242414, 2495002909531469314, 2990398800292111442, 13, 3262914559179213194, 1432153457987209466, 0, 13, 17, 2422944878404421338, 13, 13, 13, 17, 13, 13, 13, 0, 3125506660054083242, 2539260528376005862, 0] ++ suffix763
private def suffix667 : List ℕ := [0, 1246320829003218950, 0, 7783055865586334, 0, 0, 880339128663388166, 0, 0, 0, 0] ++ suffix678
private def suffix631 : List ℕ := [0, 0, 3517318183762916030, 3314656629549749238, 3545105306826567806, 3518720474423476230, 0, 3261527970924085254, 3108027952700317702, 2559877331445637126, 2983127296500789254, 3324762721605382342, 0, 0, 17, 17, 17, 17, 3351433385376477614, 3162300140631356094, 2927409624552306050, 0, 2765218613571129430, 2188758178533380798, 2073251674140844038, 1316357309742137542, 2811832635867213830, 2559429300151185414, 2353169075903766534, 1965771954806960134, 1595844367660724686, 3162858421913383406, 3145161124454503190, 2560484354697654278, 2299416970194718726, 0] ++ suffix667
private def suffix630 : List ℕ := [0] ++ suffix631
private def suffix629 : List ℕ := [710085848753762862] ++ suffix630
private def suffix622 : List ℕ := [0, 5, 5, 5, 5, 1, 1444118914861404166] ++ suffix629
private def suffix621 : List ℕ := [2460859812137645306] ++ suffix622
private def suffix617 : List ℕ := [0, 5, 5, 5] ++ suffix621
private def suffix616 : List ℕ := [5] ++ suffix617
private def suffix611 : List ℕ := [0, 5259511551817922, 21, 1141252419045291178, 21] ++ suffix616
private def suffix468 : List ℕ := [0, 6343987878754170, 689920236845003358, 5, 1488072889285472430, 1069212096169767422, 0, 7117356928104730, 6546212537931538, 6432129314449490, 7021382066710058, 5, 21, 5, 5, 21, 7522303885210494, 21, 7160791747783626, 6985303464987694, 167, 187, 7416346873235930, 7029877478230082, 6854230193613146, 79815849715693882, 7521293557316106, 167, 276428117466151210, 7864436290574306, 21, 7680143799178498, 7407876938479258, 6405671515028154, 0, 356697922990289654, 5232704458257682, 1684442854147899398, 1396124637081641558, 249644866704392958, 6301124875863194, 1095627602949251078, 726099611917640030, 1051328978498875574, 681849383062335990, 2028118254856572934, 1721574786711728134, 493454448622358534, 6925217691193574, 1569296356532555782, 1208832765230952454, 171, 187, 2495002584732206090, 2206772285654894114, 171, 6010931115124466, 1477928182473474350, 1162500449654088614, 195, 187, 2649162167348686854, 2396354331956572166, 87211471175414002, 6863498835055110, 1866375688008720390, 1469760313278664710, 0, 5303098527479554, 339408943170188118, 1288847064884408326, 21, 717720860113547270, 229691662936058682, 1945563541425817514, 5940622072686730, 914732101102585274, 834514518636754434, 501090091213518722, 2008640615926935958, 1675418223748363270, 6652615529501842, 21, 843338388348424198, 428791941475766774, 7135524639393882, 6591597842923902, 6530058540615082, 880718840781076058, 376254745125320570, 0, 5, 5, 5, 5, 5, 5, 1, 1605641563310256134, 5, 5, 5, 5, 5, 2668138990250283014, 2532837796419203078, 1318069854728613910, 1007198592718336278, 2110114832361828358, 1884820742243586054, 5, 5, 5, 5, 5, 5, 1, 5, 0, 5, 5, 5, 1308316233132167174, 5, 5, 5, 2316506933571350806, 2091195208208216630, 700813329542672958, 421449638353040246, 1578444318169550854, 1159433970148954118, 5, 5, 5, 5, 5, 5, 5, 7724450283476146, 21, 1326805302770061318, 268460060085047302] ++ suffix611
private def suffix465 : List ℕ := [0, 7011361149205534, 7450547082615402] ++ suffix468
private def suffix462 : List ℕ := [0, 1603307036248897986, 2226048057890305578] ++ suffix465
private def suffix357 : List ℕ := [0, 5, 17, 617984473350273226, 122589020843669970, 1720540545484322122, 1315225769898669698, 5, 5, 5, 5, 2189168729491766234, 1972987786432609342, 17, 17, 0, 5, 5, 5, 5, 6712293987039970, 5, 203767545520453874, 5504020869044826, 5, 5, 5, 5, 5, 5, 5, 1442665055043534846, 1262433684459995134, 2441026959715598246, 2134800326945628158, 150747449080422222, 6448169923182526, 187, 509343772899565566, 5, 5, 5, 5, 5, 5, 1758480760865552474, 1488089174719330674, 626895163549023350, 0, 17, 1477188119827199346, 1215979573124446034, 17, 5, 5, 17, 5, 5, 2711834347186360326, 17, 17, 17, 187, 2143720820469287674, 17, 17, 3360483439240279994, 5, 17, 17, 195, 1684700610181462254, 3634579714326131214, 3377707714548167622, 1963576989507819714, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2433230829602731370] ++ suffix462
private def suffix350 : List ℕ := [0, 5, 5, 1172194060044074638, 6403666000838318, 6448646714842606, 5] ++ suffix357
private def suffix349 : List ℕ := [5] ++ suffix350
private def suffix348 : List ℕ := [6327391794230126] ++ suffix349
private def suffix347 : List ℕ := [1225443155696940722] ++ suffix348
private def suffix346 : List ℕ := [6079229015489266] ++ suffix347
private def suffix345 : List ℕ := [0] ++ suffix346
private def suffix344 : List ℕ := [2407597191225823238] ++ suffix345
private def suffix343 : List ℕ := [2712715636173174074] ++ suffix344
private def suffix221 : List ℕ := [0, 879997043278296122, 87311354813216178, 2045806142339878918, 1342968073270849622, 5, 1947510007964463110, 0, 13, 304916572936091050, 9, 763712693524705742, 9, 9, 13, 5, 13, 1079377378455853106, 1759121855286621150, 2559654281803502814, 13, 359298418062022314, 9, 755233182541067094, 13, 1813446731291947902, 13, 1106948887064604942, 0, 7512275396630274, 7292896771545146, 340181201052218222, 6704138871616834, 7706347855443474, 7504393954740026, 9, 7205842624316570, 5, 5, 5, 5, 8176363173147590, 7912952568509754, 350186636362903574, 7777030116315510, 556942229629057418, 7406481334057754, 159, 159, 7894828225349618, 7627071088707850, 376764066031363314, 7275764725237418, 1106627674190337834, 629272501985064986, 1507131768241648706, 167, 431523137339405770, 8149794161268418, 611561887464681918, 26050196035072718, 0, 9, 1785292186489139206, 9, 9, 2047063561934163974, 2532976787663384582, 3428040495332373106, 3018874181194502150, 3018527130757632006, 9, 1578689339203772422, 9, 9, 2452413396717400142, 2911253819397926918, 1921375974179958790, 1, 0, 1343631912265560070, 861412921651376438, 2307007189365981190, 2063386667337498630, 9, 628122899566027166, 9, 9, 1794756627312439302, 1443326571984113670, 2388801482254462982, 2235512226879680518, 1416832654127755270, 1033965319451217926, 1, 1830636827114962950, 159, 159, 2999959145478463494, 2828268811401666878, 1209192246267289950, 167, 2190344590700453894, 1883686988421431302, 2245089737536696526, 167, 2866024592503623686, 2784669897458118662, 1615087408158052358, 1164657325944401926, 2317086850087362566, 2136793614937694214, 1079219642467878138, 7389826222212738, 2173076692135362566, 1317314208184524806, 2002210681746355354, 1416725618715784490, 2812411237772234758, 2443002268472037382, 413359729511756294, 1993346354280255494] ++ suffix343
private def suffix218 : List ℕ := [0, 2172872479132931682, 3081791076721651814] ++ suffix221
private def suffix212 : List ℕ := [0, 6905756917316026, 1173469185681820242, 214255241719380986, 7494906279627386, 890067864159549786] ++ suffix218
private def suffix211 : List ℕ := [1983756478836206066] ++ suffix212
private def suffix93 : List ℕ := [0, 5, 5, 2801245104302274050, 17, 1613349187900929738, 1122404657205868490, 2495264230245135102, 2116892016414553114, 5, 5, 5, 5, 2639667940571470530, 2414391966063131482, 3224583133789427658, 3071461338610620530, 0, 5, 5, 5, 13, 1069991947168200546, 1956708999348876182, 1641263691842188402, 5, 13, 5, 13, 13, 3009715381137832370, 13, 2452095654919288370, 2235676582192592762, 13, 13, 0, 5, 5, 2144849130365646818, 1856306797736884554, 502450433323669666, 6887606235126290, 1226686484686304674, 735495380271101738, 5, 5, 5, 5, 5, 5, 5, 5, 2055646945476189262, 1767179074603327054, 2901255387804072834, 2720671924182056342, 1344553194138024698, 862527296495975630, 159, 159, 13, 5, 5, 5, 13, 5, 2227171249212094026, 2010849173884106570, 0, 17, 2622512626231406710, 2442021504783741158, 17, 5, 3904899286822811386, 3243868134225998550, 3252387438022095806, 3994699967225221334, 5, 3001342407154332398, 3635699962785804294, 0, 17, 17, 2171348534106780086, 1792492518386955014, 17, 17, 5, 5, 17, 17, 5, 5, 2892659299521843206, 2820316158802808838, 17, 17, 17, 159, 159, 17, 17, 3464562583393007058, 3441802993081513658, 17, 17, 2929082760507159454, 195, 3698420864648212566, 3707041465063436550, 5, 5, 13, 5, 3126915375741006582, 2883660071173092294] ++ suffix211
private def suffix89 : List ℕ := [0, 2072799328971240946, 13, 3449964374519706534] ++ suffix93
private def suffix80 : List ℕ := [0, 5, 5, 5, 5, 1658811209433619710, 13, 1015333024905419886, 5] ++ suffix89
private def suffix79 : List ℕ := [2172538227211864666] ++ suffix80
private def suffix78 : List ℕ := [996801903490757246] ++ suffix79
private def suffix77 : List ℕ := [1819723951148889722] ++ suffix78
private def suffix76 : List ℕ := [2404962187161269874] ++ suffix77
private def suffix75 : List ℕ := [645149450985011954] ++ suffix76
private def suffix74 : List ℕ := [1766800844620323346] ++ suffix75
private def suffix73 : List ℕ := [0] ++ suffix74
private def suffix72 : List ℕ := [0] ++ suffix73
private def suffix70 : List ℕ := [0, 0] ++ suffix72
private def suffix48 : List ℕ := [3996032444014479674, 1903083229787716294, 0, 0, 0, 5, 2440956833590556826, 2117769353670073234, 2756208677978192330, 0, 2395921506719357106, 1919180544650771702, 2963375264597244306, 3251606429982742938, 5, 0, 0, 17, 3450389490810459658, 3940657019063859218, 3627018766727092194, 4229590781296515234] ++ suffix70
private def suffix39 : List ℕ := [4166830305395734826, 4607259591199132050, 3017418889504496154, 3958670593191532826, 17, 0, 4355172326497294522, 3994699768175614234, 3325304297799747674] ++ suffix48
private def suffix32 : List ℕ := [4120799544612035218, 0, 3634544399834068922, 0, 9, 3679447210718845378, 3761889338346198858] ++ suffix39
private def suffix21 : List ℕ := [2729187286907735294, 2612094296960667038, 0, 0, 17, 0, 0, 3324103639692941706, 0, 17, 3968337936544905410] ++ suffix32
private def suffix0 : List ℕ := [1, 374606148933324798, 0, 1, 2396538008467193854, 0, 1, 2666347998004178942, 1, 1, 3297493982679240702, 3465775066272194558, 0, 0, 0, 0, 0, 0, 0, 2179749283201027574, 1801446992096415326] ++ suffix21

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_6.v).add v.v) T1_11 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix21 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix21 = some suffix32 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix32 = some suffix39 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix39 = some suffix48 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix48 = some suffix70 := by decide +kernel

private noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add v.v) T1_11 T2_6 T3_5 v L5

private theorem ok_root_5_0 : run_root_5 T4_0 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_5_1 : run_root_5 T4_1 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_5_2 : run_root_5 T4_2 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_5_3 : run_root_5 T4_3 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_5_4 : run_root_5 T4_4 suffix70 = some suffix72 := by decide +kernel

private noncomputable def run_root_5_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add T4_5.v).add v.v) T1_11 T2_6 T3_5 T4_5 v

private theorem ok_root_5_5_0 : run_root_5_5 T5_0 suffix72 = some suffix72 := by decide +kernel

private theorem ok_root_5_5_1 : run_root_5_5 T5_1 suffix72 = some suffix73 := by decide +kernel

private theorem ok_root_5_5_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_2.l suffix74 = some suffix75 := by decide +kernel

private theorem ok_root_5_5_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_2.r suffix75 = some suffix76 := by decide +kernel

private theorem ok_root_5_5_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_2.l suffix76 = some suffix77 := by decide +kernel

private theorem ok_root_5_5_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_2.r suffix77 = some suffix78 := by decide +kernel

private theorem ok_root_5_5_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_2.l suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_5_5_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_2.r suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_5_5_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_2.l suffix78 = some suffix78 := by decide +kernel

private theorem ok_root_5_5_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_2.r suffix78 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_2.l suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_2.r suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_2.l suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_2.r suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_2.l suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_2.r suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_2.l suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_2.r suffix79 = some suffix79 := by decide +kernel

private theorem ok_root_5_5_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_2.l suffix79 = some suffix80 := by decide +kernel

private theorem ok_root_5_5_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_2.r suffix80 = some suffix89 := by decide +kernel

private theorem ok_root_5_5_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_2.l suffix89 = some suffix93 := by decide +kernel

private theorem ok_root_5_5_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_2.r suffix93 = some suffix211 := by decide +kernel

private theorem ok_root_5_5_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_2.l suffix211 = some suffix212 := by decide +kernel

private theorem ok_root_5_5_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_2.r suffix212 = some suffix218 := by decide +kernel

private theorem ok_root_5_5_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_2.l suffix218 = some suffix221 := by decide +kernel

private theorem ok_root_5_5_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_2.r suffix221 = some suffix343 := by decide +kernel

private theorem ok_root_5_5_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_2.l suffix343 = some suffix343 := by decide +kernel

private theorem ok_root_5_5_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_2.r suffix343 = some suffix343 := by decide +kernel

private theorem ok_root_5_5_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_2.l suffix343 = some suffix343 := by decide +kernel

private theorem ok_root_5_5_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_2.r suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_5_5_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_2.l suffix344 = some suffix344 := by decide +kernel

private theorem ok_root_5_5_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_2.r suffix344 = some suffix344 := by decide +kernel

private theorem ok_root_5_5_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_2.l suffix344 = some suffix344 := by decide +kernel

private theorem ok_root_5_5_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_2.r suffix344 = some suffix345 := by decide +kernel

private theorem ok_root_5_5_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add T4_5.v).add T5_2.v) T1_11 T2_6 T3_5 T4_5 T5_2 suffix73 = some suffix345 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_6 T3_5 T4_5 T5_2 suffix74 = some suffix345
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix76)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix75)
            · exact ok_root_5_5_2_b0
            · exact ok_root_5_5_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix77)
            · exact ok_root_5_5_2_b2
            · exact ok_root_5_5_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
            · exact ok_root_5_5_2_b4
            · exact ok_root_5_5_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
            · exact ok_root_5_5_2_b6
            · exact ok_root_5_5_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b8
            · exact ok_root_5_5_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b10
            · exact ok_root_5_5_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b12
            · exact ok_root_5_5_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_5_5_2_b14
            · exact ok_root_5_5_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix211)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix89)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix80)
            · exact ok_root_5_5_2_b16
            · exact ok_root_5_5_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
            · exact ok_root_5_5_2_b18
            · exact ok_root_5_5_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix218)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix212)
            · exact ok_root_5_5_2_b20
            · exact ok_root_5_5_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix221)
            · exact ok_root_5_5_2_b22
            · exact ok_root_5_5_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
            · exact ok_root_5_5_2_b24
            · exact ok_root_5_5_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix343)
            · exact ok_root_5_5_2_b26
            · exact ok_root_5_5_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
            · exact ok_root_5_5_2_b28
            · exact ok_root_5_5_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
            · exact ok_root_5_5_2_b30
            · exact ok_root_5_5_2_b31

private theorem ok_root_5_5_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_3.l suffix346 = some suffix347 := by decide +kernel

private theorem ok_root_5_5_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.l T4_5.l T5_3.r suffix347 = some suffix347 := by decide +kernel

private theorem ok_root_5_5_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_3.l suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_5_5_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.l T4_5.r T5_3.r suffix348 = some suffix348 := by decide +kernel

private theorem ok_root_5_5_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_3.l suffix348 = some suffix348 := by decide +kernel

private theorem ok_root_5_5_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.r T4_5.l T5_3.r suffix348 = some suffix348 := by decide +kernel

private theorem ok_root_5_5_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_3.l suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_5_5_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.l T3_5.r T4_5.r T5_3.r suffix349 = some suffix349 := by decide +kernel

private theorem ok_root_5_5_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_3.l suffix349 = some suffix349 := by decide +kernel

private theorem ok_root_5_5_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.l T4_5.l T5_3.r suffix349 = some suffix349 := by decide +kernel

private theorem ok_root_5_5_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_3.l suffix349 = some suffix350 := by decide +kernel

private theorem ok_root_5_5_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.l T4_5.r T5_3.r suffix350 = some suffix350 := by decide +kernel

private theorem ok_root_5_5_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_3.l suffix350 = some suffix350 := by decide +kernel

private theorem ok_root_5_5_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.r T4_5.l T5_3.r suffix350 = some suffix350 := by decide +kernel

private theorem ok_root_5_5_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_3.l suffix350 = some suffix350 := by decide +kernel

private theorem ok_root_5_5_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.l T2_6.r T3_5.r T4_5.r T5_3.r suffix350 = some suffix350 := by decide +kernel

private theorem ok_root_5_5_3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_3.l suffix350 = some suffix357 := by decide +kernel

private theorem ok_root_5_5_3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.l T4_5.l T5_3.r suffix357 = some suffix357 := by decide +kernel

private theorem ok_root_5_5_3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_3.l suffix357 = some suffix462 := by decide +kernel

private theorem ok_root_5_5_3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.l T4_5.r T5_3.r suffix462 = some suffix465 := by decide +kernel

private theorem ok_root_5_5_3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_3.l suffix465 = some suffix468 := by decide +kernel

private theorem ok_root_5_5_3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.r T4_5.l T5_3.r suffix468 = some suffix468 := by decide +kernel

private theorem ok_root_5_5_3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_3.l suffix468 = some suffix611 := by decide +kernel

private theorem ok_root_5_5_3_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.l T3_5.r T4_5.r T5_3.r suffix611 = some suffix616 := by decide +kernel

private theorem ok_root_5_5_3_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_3.l suffix616 = some suffix617 := by decide +kernel

private theorem ok_root_5_5_3_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.l T4_5.l T5_3.r suffix617 = some suffix617 := by decide +kernel

private theorem ok_root_5_5_3_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_3.l suffix617 = some suffix621 := by decide +kernel

private theorem ok_root_5_5_3_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.l.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.l T4_5.r T5_3.r suffix621 = some suffix622 := by decide +kernel

private theorem ok_root_5_5_3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_3.l suffix622 = some suffix622 := by decide +kernel

private theorem ok_root_5_5_3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.l.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.r T4_5.l T5_3.r suffix622 = some suffix622 := by decide +kernel

private theorem ok_root_5_5_3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.l.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_3.l suffix622 = some suffix629 := by decide +kernel

private theorem ok_root_5_5_3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_5.r.v).add T4_5.r.v).add T5_3.r.v) T1_11.r T2_6.r T3_5.r T4_5.r T5_3.r suffix629 = some suffix630 := by decide +kernel

private theorem ok_root_5_5_3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_5.v).add T4_5.v).add T5_3.v) T1_11 T2_6 T3_5 T4_5 T5_3 suffix345 = some suffix630 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_6 T3_5 T4_5 T5_3 suffix346 = some suffix630
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix347)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix347)
            · exact ok_root_5_5_3_b0
            · exact ok_root_5_5_3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
            · exact ok_root_5_5_3_b2
            · exact ok_root_5_5_3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
            · exact ok_root_5_5_3_b4
            · exact ok_root_5_5_3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
            · exact ok_root_5_5_3_b6
            · exact ok_root_5_5_3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
            · exact ok_root_5_5_3_b8
            · exact ok_root_5_5_3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_5_5_3_b10
            · exact ok_root_5_5_3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_5_5_3_b12
            · exact ok_root_5_5_3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_5_5_3_b14
            · exact ok_root_5_5_3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix616)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix357)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix357)
            · exact ok_root_5_5_3_b16
            · exact ok_root_5_5_3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
            · exact ok_root_5_5_3_b18
            · exact ok_root_5_5_3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
            · exact ok_root_5_5_3_b20
            · exact ok_root_5_5_3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix611)
            · exact ok_root_5_5_3_b22
            · exact ok_root_5_5_3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix617)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix617)
            · exact ok_root_5_5_3_b24
            · exact ok_root_5_5_3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix621)
            · exact ok_root_5_5_3_b26
            · exact ok_root_5_5_3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
            · exact ok_root_5_5_3_b28
            · exact ok_root_5_5_3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix629)
            · exact ok_root_5_5_3_b30
            · exact ok_root_5_5_3_b31

private theorem ok_root_5_5_4 : run_root_5_5 T5_4 suffix630 = some suffix631 := by decide +kernel

private theorem ok_root_5_5_5 : run_root_5_5 T5_5 suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_5_5_6 : run_root_5_5 T5_6 suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_5_5_7 : run_root_5_5 T5_7 suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_5_5_8 : run_root_5_5 T5_8 suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_5_5_9 : run_root_5_5 T5_9 suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_5_5_10 : run_root_5_5 T5_10 suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_5_5_11 : run_root_5_5 T5_11 suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_5_5 : run_root_5 T4_5 suffix72 = some suffix631 := by
  have h12 : allH [] run_root_5_5 suffix631 = some suffix631 := rfl
  have h11 := prepend (f := run_root_5_5) ok_root_5_5_11 h12
  have h10 := prepend (f := run_root_5_5) ok_root_5_5_10 h11
  have h9 := prepend (f := run_root_5_5) ok_root_5_5_9 h10
  have h8 := prepend (f := run_root_5_5) ok_root_5_5_8 h9
  have h7 := prepend (f := run_root_5_5) ok_root_5_5_7 h8
  have h6 := prepend (f := run_root_5_5) ok_root_5_5_6 h7
  have h5 := prepend (f := run_root_5_5) ok_root_5_5_5 h6
  have h4 := prepend (f := run_root_5_5) ok_root_5_5_4 h5
  have h3 := prepend (f := run_root_5_5) ok_root_5_5_3 h4
  have h2 := prepend (f := run_root_5_5) ok_root_5_5_2 h3
  have h1 := prepend (f := run_root_5_5) ok_root_5_5_1 h2
  have h0 := prepend (f := run_root_5_5) ok_root_5_5_0 h1
  exact h0

private theorem ok_root_5_6 : run_root_5 T4_6 suffix631 = some suffix667 := by decide +kernel

private theorem ok_root_5_7 : run_root_5 T4_7 suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_5_8 : run_root_5 T4_8 suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_5_9 : run_root_5 T4_9 suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_5_10 : run_root_5 T4_10 suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_5_11 : run_root_5 T4_11 suffix667 = some suffix667 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix70 = some suffix667 := by
  have h12 : allH [] run_root_5 suffix667 = some suffix667 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

private theorem ok_root_6 : run_root T3_6 suffix667 = some suffix678 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix678 = some suffix763 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix763 = some suffix783 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix783 = some suffix793 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix793 = some suffix906 := by decide +kernel

private noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_11.v).add v.v) T1_11 T2_6 T3_11 v L5

private theorem ok_root_11_0 : run_root_11 T4_0 suffix906 = some suffix908 := by decide +kernel

private theorem ok_root_11_1 : run_root_11 T4_1 suffix908 = some suffix908 := by decide +kernel

private theorem ok_root_11_2 : run_root_11 T4_2 suffix908 = some suffix915 := by decide +kernel

private noncomputable def run_root_11_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_11.v).add T4_3.v).add v.v) T1_11 T2_6 T3_11 T4_3 v

private theorem ok_root_11_3_0 : run_root_11_3 T5_0 suffix915 = some suffix977 := by decide +kernel

private theorem ok_root_11_3_1 : run_root_11_3 T5_1 suffix977 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_2 : run_root_11_3 T5_2 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_3 : run_root_11_3 T5_3 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_4 : run_root_11_3 T5_4 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_5 : run_root_11_3 T5_5 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_6 : run_root_11_3 T5_6 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_7 : run_root_11_3 T5_7 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_8 : run_root_11_3 T5_8 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_9 : run_root_11_3 T5_9 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_11_3_10 : run_root_11_3 T5_10 suffix978 = some suffix979 := by decide +kernel

private theorem ok_root_11_3_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.l T4_3.l T5_11.l suffix980 = some suffix981 := by decide +kernel

private theorem ok_root_11_3_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.l T4_3.l T5_11.r suffix981 = some suffix982 := by decide +kernel

private theorem ok_root_11_3_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.l T4_3.r T5_11.l suffix982 = some suffix982 := by decide +kernel

private theorem ok_root_11_3_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.l T4_3.r T5_11.r suffix982 = some suffix983 := by decide +kernel

private theorem ok_root_11_3_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.r T4_3.l T5_11.l suffix983 = some suffix983 := by decide +kernel

private theorem ok_root_11_3_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.r T4_3.l T5_11.r suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_11_3_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.r T4_3.r T5_11.l suffix984 = some suffix984 := by decide +kernel

private theorem ok_root_11_3_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.r T4_3.r T5_11.r suffix984 = some suffix984 := by decide +kernel

private theorem ok_root_11_3_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.l T4_3.l T5_11.l suffix984 = some suffix985 := by decide +kernel

private theorem ok_root_11_3_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.l T4_3.l T5_11.r suffix985 = some suffix1002 := by decide +kernel

private theorem ok_root_11_3_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.l T4_3.r T5_11.l suffix1002 = some suffix1007 := by decide +kernel

private theorem ok_root_11_3_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.l T4_3.r T5_11.r suffix1007 = some suffix1027 := by decide +kernel

private theorem ok_root_11_3_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.r T4_3.l T5_11.l suffix1027 = some suffix1027 := by decide +kernel

private theorem ok_root_11_3_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.r T4_3.l T5_11.r suffix1027 = some suffix1028 := by decide +kernel

private theorem ok_root_11_3_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.r T4_3.r T5_11.l suffix1028 = some suffix1028 := by decide +kernel

private theorem ok_root_11_3_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.r T4_3.r T5_11.r suffix1028 = some suffix1033 := by decide +kernel

private theorem ok_root_11_3_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.l T4_3.l T5_11.l suffix1033 = some suffix1034 := by decide +kernel

private theorem ok_root_11_3_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.l T4_3.l T5_11.r suffix1034 = some suffix1035 := by decide +kernel

private theorem ok_root_11_3_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.l T4_3.r T5_11.l suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_11_3_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.l T4_3.r T5_11.r suffix1035 = some suffix1036 := by decide +kernel

private theorem ok_root_11_3_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.r T4_3.l T5_11.l suffix1036 = some suffix1036 := by decide +kernel

private theorem ok_root_11_3_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.r T4_3.l T5_11.r suffix1036 = some suffix1037 := by decide +kernel

private theorem ok_root_11_3_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.r T4_3.r T5_11.l suffix1037 = some suffix1037 := by decide +kernel

private theorem ok_root_11_3_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.r T4_3.r T5_11.r suffix1037 = some suffix1038 := by decide +kernel

private theorem ok_root_11_3_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.l T4_3.l T5_11.l suffix1038 = some suffix1041 := by decide +kernel

private theorem ok_root_11_3_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.l T4_3.l T5_11.r suffix1041 = some suffix1053 := by decide +kernel

private theorem ok_root_11_3_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.l T4_3.r T5_11.l suffix1053 = some suffix1061 := by decide +kernel

private theorem ok_root_11_3_11_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.l suffix1062 = some suffix1063 := by decide +kernel

private theorem ok_root_11_3_11_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.r suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_11_3_11_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.l suffix1064 = some suffix1065 := by decide +kernel

private theorem ok_root_11_3_11_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.r suffix1065 = some suffix1066 := by decide +kernel

private theorem ok_root_11_3_11_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.l suffix1066 = some suffix1067 := by decide +kernel

private theorem ok_root_11_3_11_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.r suffix1067 = some suffix1068 := by decide +kernel

private theorem ok_root_11_3_11_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.l suffix1068 = some suffix1069 := by decide +kernel

private theorem ok_root_11_3_11_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.r suffix1069 = some suffix1070 := by decide +kernel

private theorem ok_root_11_3_11_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.l suffix1070 = some suffix1101 := by decide +kernel

private theorem ok_root_11_3_11_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.r suffix1101 = some suffix1127 := by decide +kernel

private theorem ok_root_11_3_11_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.l suffix1127 = some suffix1156 := by decide +kernel

private theorem ok_root_11_3_11_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.r suffix1156 = some suffix1179 := by decide +kernel

private theorem ok_root_11_3_11_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.l suffix1179 = some suffix1197 := by decide +kernel

private theorem ok_root_11_3_11_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.r suffix1197 = some suffix1230 := by decide +kernel

private theorem ok_root_11_3_11_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.l suffix1230 = some suffix1241 := by decide +kernel

private theorem ok_root_11_3_11_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.r suffix1241 = some suffix1267 := by decide +kernel

private theorem ok_root_11_3_11_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.l suffix1267 = some suffix1268 := by decide +kernel

private theorem ok_root_11_3_11_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.r suffix1268 = some suffix1269 := by decide +kernel

private theorem ok_root_11_3_11_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.l suffix1269 = some suffix1270 := by decide +kernel

private theorem ok_root_11_3_11_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.r suffix1270 = some suffix1271 := by decide +kernel

private theorem ok_root_11_3_11_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.l suffix1271 = some suffix1272 := by decide +kernel

private theorem ok_root_11_3_11_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.r suffix1272 = some suffix1273 := by decide +kernel

private theorem ok_root_11_3_11_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.l suffix1273 = some suffix1273 := by decide +kernel

private theorem ok_root_11_3_11_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.r suffix1273 = some suffix1274 := by decide +kernel

private theorem ok_root_11_3_11_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.l suffix1274 = some suffix1279 := by decide +kernel

private theorem ok_root_11_3_11_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.r suffix1279 = some suffix1280 := by decide +kernel

private theorem ok_root_11_3_11_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.l suffix1280 = some suffix1294 := by decide +kernel

private theorem ok_root_11_3_11_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.r suffix1294 = some suffix1304 := by decide +kernel

private theorem ok_root_11_3_11_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.l suffix1304 = some suffix1305 := by decide +kernel

private theorem ok_root_11_3_11_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.r suffix1305 = some suffix1306 := by decide +kernel

private theorem ok_root_11_3_11_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.l suffix1306 = some suffix1313 := by decide +kernel

private theorem ok_root_11_3_11_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.r suffix1313 = some suffix1333 := by decide +kernel

private theorem ok_root_11_3_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.l T4_3.r T5_11.r suffix1061 = some suffix1333 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_6.r T3_11.l T4_3.r T5_11.r suffix1062 = some suffix1333
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1267)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1070)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1066)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1064)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1063)
            · exact ok_root_11_3_11_b27_b0
            · exact ok_root_11_3_11_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1065)
            · exact ok_root_11_3_11_b27_b2
            · exact ok_root_11_3_11_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1068)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1067)
            · exact ok_root_11_3_11_b27_b4
            · exact ok_root_11_3_11_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1069)
            · exact ok_root_11_3_11_b27_b6
            · exact ok_root_11_3_11_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1179)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1101)
            · exact ok_root_11_3_11_b27_b8
            · exact ok_root_11_3_11_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1156)
            · exact ok_root_11_3_11_b27_b10
            · exact ok_root_11_3_11_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1230)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1197)
            · exact ok_root_11_3_11_b27_b12
            · exact ok_root_11_3_11_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1241)
            · exact ok_root_11_3_11_b27_b14
            · exact ok_root_11_3_11_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1274)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1271)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1268)
            · exact ok_root_11_3_11_b27_b16
            · exact ok_root_11_3_11_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
            · exact ok_root_11_3_11_b27_b18
            · exact ok_root_11_3_11_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1272)
            · exact ok_root_11_3_11_b27_b20
            · exact ok_root_11_3_11_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1273)
            · exact ok_root_11_3_11_b27_b22
            · exact ok_root_11_3_11_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1304)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1280)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1279)
            · exact ok_root_11_3_11_b27_b24
            · exact ok_root_11_3_11_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1294)
            · exact ok_root_11_3_11_b27_b26
            · exact ok_root_11_3_11_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1306)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1305)
            · exact ok_root_11_3_11_b27_b28
            · exact ok_root_11_3_11_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1313)
            · exact ok_root_11_3_11_b27_b30
            · exact ok_root_11_3_11_b27_b31

private theorem ok_root_11_3_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.r T4_3.l T5_11.l suffix1333 = some suffix1333 := by decide +kernel

private theorem ok_root_11_3_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.r T4_3.l T5_11.r suffix1333 = some suffix1337 := by decide +kernel

private theorem ok_root_11_3_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.r T4_3.r T5_11.l suffix1337 = some suffix1337 := by decide +kernel

private theorem ok_root_11_3_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.r T4_3.r T5_11.r suffix1337 = some suffix1358 := by decide +kernel

private theorem ok_root_11_3_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_11.v).add T4_3.v).add T5_11.v) T1_11 T2_6 T3_11 T4_3 T5_11 suffix979 = some suffix1358 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_6 T3_11 T4_3 T5_11 suffix980 = some suffix1358
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1033)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix984)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix983)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix982)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix981)
            · exact ok_root_11_3_11_b0
            · exact ok_root_11_3_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix982)
            · exact ok_root_11_3_11_b2
            · exact ok_root_11_3_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix984)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix983)
            · exact ok_root_11_3_11_b4
            · exact ok_root_11_3_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix984)
            · exact ok_root_11_3_11_b6
            · exact ok_root_11_3_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1002)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix985)
            · exact ok_root_11_3_11_b8
            · exact ok_root_11_3_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1007)
            · exact ok_root_11_3_11_b10
            · exact ok_root_11_3_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1028)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
            · exact ok_root_11_3_11_b12
            · exact ok_root_11_3_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1028)
            · exact ok_root_11_3_11_b14
            · exact ok_root_11_3_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1038)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1036)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1035)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1034)
            · exact ok_root_11_3_11_b16
            · exact ok_root_11_3_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1035)
            · exact ok_root_11_3_11_b18
            · exact ok_root_11_3_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1036)
            · exact ok_root_11_3_11_b20
            · exact ok_root_11_3_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1037)
            · exact ok_root_11_3_11_b22
            · exact ok_root_11_3_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1333)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1041)
            · exact ok_root_11_3_11_b24
            · exact ok_root_11_3_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1061)
            · exact ok_root_11_3_11_b26
            · exact ok_root_11_3_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1333)
            · exact ok_root_11_3_11_b28
            · exact ok_root_11_3_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1337)
            · exact ok_root_11_3_11_b30
            · exact ok_root_11_3_11_b31

private theorem ok_root_11_3 : run_root_11 T4_3 suffix915 = some suffix1358 := by
  have h12 : allH [] run_root_11_3 suffix1358 = some suffix1358 := rfl
  have h11 := prepend (f := run_root_11_3) ok_root_11_3_11 h12
  have h10 := prepend (f := run_root_11_3) ok_root_11_3_10 h11
  have h9 := prepend (f := run_root_11_3) ok_root_11_3_9 h10
  have h8 := prepend (f := run_root_11_3) ok_root_11_3_8 h9
  have h7 := prepend (f := run_root_11_3) ok_root_11_3_7 h8
  have h6 := prepend (f := run_root_11_3) ok_root_11_3_6 h7
  have h5 := prepend (f := run_root_11_3) ok_root_11_3_5 h6
  have h4 := prepend (f := run_root_11_3) ok_root_11_3_4 h5
  have h3 := prepend (f := run_root_11_3) ok_root_11_3_3 h4
  have h2 := prepend (f := run_root_11_3) ok_root_11_3_2 h3
  have h1 := prepend (f := run_root_11_3) ok_root_11_3_1 h2
  have h0 := prepend (f := run_root_11_3) ok_root_11_3_0 h1
  exact h0

private theorem ok_root_11_4 : run_root_11 T4_4 suffix1358 = some suffix1381 := by decide +kernel

private theorem ok_root_11_5 : run_root_11 T4_5 suffix1381 = some suffix1381 := by decide +kernel

private theorem ok_root_11_6 : run_root_11 T4_6 suffix1381 = some suffix1381 := by decide +kernel

private theorem ok_root_11_7 : run_root_11 T4_7 suffix1381 = some suffix1383 := by decide +kernel

private theorem ok_root_11_8 : run_root_11 T4_8 suffix1383 = some suffix1384 := by decide +kernel

private theorem ok_root_11_9 : run_root_11 T4_9 suffix1384 = some suffix1384 := by decide +kernel

private theorem ok_root_11_10 : run_root_11 T4_10 suffix1384 = some suffix1384 := by decide +kernel

private theorem ok_root_11_11 : run_root_11 T4_11 suffix1384 = some suffix1386 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix906 = some suffix1386 := by
  have h12 : allH [] run_root_11 suffix1386 = some suffix1386 := rfl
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

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_11.v).add T2_6.v) T1_11 T2_6 L3 L4 L5 suffix0 = some suffix1386 := by
  have h12 : allH [] run_root suffix1386 = some suffix1386 := rfl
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
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_11 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab11_06
