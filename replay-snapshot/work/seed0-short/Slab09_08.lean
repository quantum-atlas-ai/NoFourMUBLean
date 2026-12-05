import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix1343 : List ℕ := []
private def suffix1340 : List ℕ := [0, 2774224356905757642, 0] ++ suffix1343
private def suffix1339 : List ℕ := [17] ++ suffix1340
private def suffix1327 : List ℕ := [0, 13, 0, 1417583986464291634, 1507440964358789746, 1786602431165307770, 13, 0, 0, 1795486777175431962, 1966482808347036678, 0] ++ suffix1339
private def suffix1326 : List ℕ := [0] ++ suffix1327
private def suffix1295 : List ℕ := [0, 0, 17, 2882310274728586438, 17, 0, 3422741073573608838, 0, 17, 5, 17, 5, 2234671459962189754, 17, 1740643232259242138, 5, 17, 5, 1560842388694293034, 2810252189971238106, 2100025461978004838, 1858211673567214570, 1867069614118443914, 1604505473388478462, 1488837064408005974, 2180734546079210630, 3148285865212628990, 17, 3986266371586109438, 2019585311548272086, 1515049516656517118] ++ suffix1326
private def suffix1047 : List ℕ := [0, 3431748846158776714, 3688980265603201418, 0, 3598556937569765834, 2972883268871723610, 2586623798946986850, 0, 9, 3643901157875681882, 3643619889057712490, 1, 1, 9, 9, 3126181243055413778, 9, 1, 1, 1, 0, 3481288150660360402, 17, 17, 3062454253258008986, 17, 0, 17, 3571360238183065682, 3395720161701996362, 1, 17, 3976683598896343770, 3751504008085055914, 17, 3197940396995921946, 3161665506941167394, 2435, 2467, 2828407097385585026, 2702165922317346818, 1, 3571369489642494290, 3724666815285820550, 2467, 17, 1, 3188553981758434098, 0, 17, 17, 17, 2467, 17, 17, 17, 2467, 2467, 2990396023054371242, 17, 1900524522732776702, 17, 1, 17, 3395894910515449854, 0, 17, 3913633366575860546, 17, 1, 17, 1, 17, 3832568556102872390, 3526324240672426914, 1, 1, 17, 1, 1, 1, 1, 1, 1, 2404927752817430294, 0, 13, 13, 0, 13, 3688681199617706834, 13, 13, 2865723134404681334, 943007150851325618, 13, 2447, 2252798178126843342, 1353674741377506918, 13, 3091166997452820278, 13, 13, 1435460813962411238, 13, 0, 3463545197788731938, 3350683498237794594, 2596122880672504538, 2505858309957876210, 13, 3652678788266548798, 2641352741900778854, 0, 3526323378227595674, 3278625965306066914, 2703496788815215410, 2478335206893811994, 3206567632760138338, 3008409815798274234, 2415257616629283762, 2271134362462321106, 3734077834736675990, 3859589311765507074, 13, 2874932640970759390, 13, 3472350086777895990, 2631650300405849326, 2435, 2459, 2447, 2459, 1954777750576741598, 1783650722395453842, 1227416257582595134, 1317321798689225218, 2479, 2467, 2447, 2459, 2640384822008614582, 2504718281105309294, 1786108265868369710, 1632836799996886454, 0, 3062453616694982274, 17, 2325257379748247482, 17, 3553345155278060090, 3305647652262754538, 2667688528841800474, 2505541895556430258, 3269618275750165170, 17, 2487447709661789042, 2459, 1937328684415317218, 2459, 1524400313870579386, 1783994538352703314, 1784179659781436962, 1380258282383341698, 2467, 2467, 2459, 1740774890069293474, 2306287819644992582, 2162393319705934274, 1623654327547591562, 1632521218911369746, 0, 1948185685705882418, 1894019864608111034, 13, 2128452738239954030, 13, 1151818771837483866, 1219148904113633738, 1219469841023130330, 1201367722101692922, 1088587967204686770, 1142446844312287818, 1615698033120926974, 1570526062477745090, 13, 1516588694943333146, 13, 1390337877874728038, 13, 1444003404094372594, 816444573533339526, 1149505469757259038, 926150071131569470, 1043015679965396038, 0, 13, 3743384100390940126, 13, 3217487714275971070, 3181203898935431166, 13, 2281803531804712894, 1, 1, 2092449814195740670, 1, 13, 1, 0, 3860002701461827022, 3832567901814488366, 2983265321956925038, 2820995461622529318, 3544724339443178902, 17, 2784957405148749350, 2658707477012413734, 1, 3824316951332523902, 13, 2992501365231107942, 3144796955363627006, 3090195318965174270, 2146502578693176806, 2047265465238740094, 2820322097836056542, 2693772964880449334, 1948194257781006062, 1866945261998177598, 1, 3082195504422637566, 2416859130614468374, 2308632380026527206, 1, 1, 1, 2200413712567172798, 1876717394860695038, 1858404740937161886, 1839394998331785190, 1694937474917769214, 1426005974950092374, 861868138436329470, 0, 1, 3406577299676806874] ++ suffix1295
private def suffix1046 : List ℕ := [0] ++ suffix1047
private def suffix1038 : List ℕ := [0, 0, 5, 4328406729407600274, 3770284835143162138, 3616397753926457682, 0, 17] ++ suffix1046
private def suffix1037 : List ℕ := [2867980483998774158] ++ suffix1038
private def suffix1016 : List ℕ := [0, 0, 3380391330168436602, 3629896958470743194, 3011955518382241210, 0, 2138634619513682290, 1697184832720468754, 0, 2372016648614836634, 2111156350761744538, 2119922035415488546, 1768847388551256562, 1822675500707371346, 2020938913441643330, 2002757784301664954, 2363045419483724594, 0, 2299775843929692370, 9, 9] ++ suffix1037
private def suffix1015 : List ℕ := [3580369482942318674] ++ suffix1016
private def suffix904 : List ℕ := [0, 17, 4183850282842240834, 4607322672636306754, 0, 0, 17, 17, 17, 3531143161984431722, 0, 17, 2900325864332771702, 17, 17, 3111995903488460882, 17, 17, 3922642700029802786, 4517118153902664442, 17, 0, 17, 17, 17, 17, 4021721032201955954, 17, 17, 3053448013300509674, 17, 17, 4481518454562770942, 4418037342713819110, 17, 4246899935130849230, 17, 17, 17, 0, 4363994894943712262, 3670440106121721506, 2776075158908041202, 4021790505468689590, 4072049954950050626, 9, 0, 3080653771785630366, 2379591765016442082, 17, 5, 3652434349019625058, 2622935222508844986, 17, 2496658348166871114, 2207963274744426950, 1767815136875115650, 2045688209253331782, 1659561422708798810, 3503809194727032454, 2415286773992125842, 1966228219866568562, 9, 2567059678458087534, 2270951409119655522, 1839907322101495818, 1830777149468964730, 2549994797750286234, 2020288938861287562, 0, 21, 9, 9, 21, 9, 0, 4400022123540503598, 9, 3886611689411230706, 2776092054990617498, 21, 4085358835046539262, 9, 4215829968072542570, 9, 9, 9, 3413735767933094750, 2658321973188229802, 2119341218398239418, 9, 9, 9, 9, 9, 3109349601240256326, 2875048462250057158, 9, 9, 2460735919510150010, 2137496637863467730, 9, 2811753288690760010, 0, 3450564271004069886, 3207088845168472062, 0, 2542407076285025678, 9, 9, 9] ++ suffix1015
private def suffix899 : List ℕ := [0, 21, 3182383029446062078, 2803817615055974094, 2290847276935720022] ++ suffix904
private def suffix897 : List ℕ := [0, 3743627533993623550] ++ suffix899
private def suffix873 : List ℕ := [0, 2443890104292621218, 9, 9, 2362754714622712886, 2281593452069714786, 2065763769123224426, 9, 13, 9, 2065904867388447506, 9, 9, 9, 1957774324067933066, 1912650564432624338, 1813756047634184962, 9, 9, 9, 2128946139660987518, 9, 9, 9] ++ suffix897
private def suffix872 : List ℕ := [2273061074333924438] ++ suffix873
private def suffix839 : List ℕ := [0, 4607873132674690574, 4607468778151820614, 3244932080868769118, 2992625446836214746, 4274369051308469798, 4273920682090675574, 3208647673166601878, 2965339553964874966, 21, 21, 21, 21, 4013982707148304326, 4085710516002664446, 3200009944177852358, 3001728904897707614, 2463, 2463, 2463, 1226398130065682970, 2463, 2467, 3573505437019090542, 3235586584220294130, 3465784677054779390, 3398116556245290950, 2588207654046715286, 9, 3307850569436991486, 3262647601537052670, 2516053006633061966, 2398819000955825454] ++ suffix872
private def suffix812 : List ℕ := [0, 4356379425111125686, 4563188765834170046, 3483798199668575990, 3528790214806703902, 3959965900946902582, 4094717647757798966, 13, 3235818744960794278, 21, 3897161796063883118, 13, 3771897159369621502, 3825817337858080766, 2858752707821277182, 2615334603063758286, 3483402625675800574, 3492207608827858942, 2633321814698618878, 2462079887791165110, 3528957925991882750, 3501883688693592062, 2741488005979197174, 1, 3353018361475182590, 13, 2660326094886326206] ++ suffix839
private def suffix811 : List ℕ := [9] ++ suffix812
private def suffix810 : List ℕ := [2606389427432000250] ++ suffix811
private def suffix793 : List ℕ := [0, 21, 21, 21, 21, 21, 21, 21, 21, 4069346736891645670, 4608768597766604850, 2543216127864490874, 9, 21, 21, 21, 21] ++ suffix810
private def suffix778 : List ℕ := [0, 21, 21, 21, 21, 21, 21, 21, 21, 3907304653297033038, 4177547087136980990, 2994019455779565334, 2723544487314984174, 21, 21] ++ suffix793
private def suffix746 : List ℕ := [0, 2101309262490761018, 2038162359876318866, 1795521918615418906, 5, 1975085173187803138, 5, 5, 2308676742744357362, 2218508276641675538, 2002704870304995802, 9, 2173489339978185386, 2101308952909183394, 1894591944940272218, 5, 1498478286735333170, 1516325731385210474, 1471544564001781778, 1471465536603649898, 1372236562271565818, 1417105639078885162, 1336410058052696226, 5, 1840725109358598546, 1804590948202092746, 1723701930740816274, 9, 1696556964336196130, 1660422828949469522, 1615606623331932674, 1597522010697185650] ++ suffix778
private def suffix714 : List ℕ := [0, 2451, 2182505601941108802, 1885795628579887610, 1831638418849708274, 2119454472852732594, 2029242331311372570, 1732629084690684594, 1696477507500374426, 2588171700876500134, 2425893104695982874, 13, 2056826990152383122, 13, 2272682472967601122, 1939706856943000346, 2443, 2459, 1507753294380390834, 1489642353596160210, 2451, 1309396981503736106, 1363602767313779274, 1345500639802415466, 1967093621416004546, 1894891209671006858, 1777907476032838402, 1750798123496938042, 1795895022406876254, 1741707043531062050, 1660796147506420586, 1633686812150373034] ++ suffix746
private def suffix681 : List ℕ := [0, 2455, 3395720804786975430, 2455, 2514673176621872394, 3341676999767004506, 3107490162431202378, 2514496688077403842, 2361418650520385026, 2463, 4003705937666217826, 4607741380627499674, 2839134040613714058, 3922640453470583210, 3598381773894490178, 2902007745022524082, 2658805157529123114, 2455, 2467, 2455, 1758939793024087226, 2459, 2467, 2459, 1632636435880211922, 2463, 2463, 2455, 2455, 2463, 2467, 2459, 2467] ++ suffix714
private def suffix648 : List ℕ := [0, 2435, 2455, 2451, 2455, 2435, 2459, 2447, 2459, 4607837924217801782, 2463, 3591515155133500726, 4607807316948671102, 4184393817108802710, 4309949377572989850, 3208542061266373934, 3208322158383840446, 2435, 2435, 2435, 2455, 2435, 2435, 2435, 2459, 2435, 2463, 2475, 2463, 2435, 2463, 2475, 2459] ++ suffix681
private def suffix628 : List ℕ := [0, 1, 2236575769755121234, 2155379258514470346, 1, 21, 2416851326659475778, 9, 9, 1, 1687708824900425330, 1660555440359888314, 1, 1, 9, 9, 1975886055126284546, 9, 9, 9] ++ suffix648
private def suffix599 : List ℕ := [0, 4610847096367710806, 2552153121585083946, 2201149161292159074, 1, 2451, 2371868089806485306, 2047969393198659890, 1975797759189219378, 21, 21, 2732383972392795090, 2552082125775264346, 2237093991700241138, 2155932724852283922, 4012704545856295354, 1922137923851105946, 1787082359400749154, 1, 2443, 2455, 1651912626129950994, 1624785672818112562, 2264472406756698746, 9, 2129293817263418146, 2039063778509720050, 1895027600652270226, 1858911040271718858] ++ suffix628
private def suffix566 : List ℕ := [0, 4454427855398952966, 3815136807569674246, 3325752461045527022, 9, 2455, 3778527150919594134, 2455, 2676978916748424174, 21, 21, 21, 21, 2455, 4598181380092245538, 2455, 3028540551776393162, 4460503165767930218, 2803213035574853638, 2219143175886852742, 9, 2455, 2658587519720280070, 2455, 1903319181382644582, 4609894969867441730, 9, 9, 9, 2455, 2463, 2455, 2218737688024291250] ++ suffix599
private def suffix533 : List ℕ := [0, 2455, 2455, 2455, 2455, 2455, 2455, 2455, 2455, 21, 21, 21, 21, 4608269490936634146, 2455, 4132228585020968270, 2455, 2455, 2455, 2455, 2455, 2435, 2455, 2443, 2455, 3673030590359149154, 4609889829613643274, 3084400106151406562, 4610527107969569966, 2463, 2455, 2471, 2455] ++ suffix566
private def suffix532 : List ℕ := [2830706829044579242] ++ suffix533
private def suffix531 : List ℕ := [13] ++ suffix532
private def suffix530 : List ℕ := [4607371608443313622] ++ suffix531
private def suffix529 : List ℕ := [3986943517710216246] ++ suffix530
private def suffix528 : List ℕ := [21] ++ suffix529
private def suffix527 : List ℕ := [21] ++ suffix528
private def suffix526 : List ℕ := [2902342473181296698] ++ suffix527
private def suffix525 : List ℕ := [3136739699574438162] ++ suffix526
private def suffix524 : List ℕ := [4039734563163362986] ++ suffix525
private def suffix523 : List ℕ := [4571158044564625290] ++ suffix524
private def suffix522 : List ℕ := [3388942665201481226] ++ suffix523
private def suffix521 : List ℕ := [3952172895622395458] ++ suffix522
private def suffix520 : List ℕ := [4607531713343681510] ++ suffix521
private def suffix503 : List ℕ := [0, 21, 21, 21, 21, 21, 21, 21, 21, 4598180673949910666, 4309950671049917794, 4607758844962801458, 4607442502981195026, 21, 21, 21, 21] ++ suffix520
private def suffix502 : List ℕ := [0] ++ suffix503
private def suffix381 : List ℕ := [0, 4185647330202744794, 0, 13, 21, 21, 21, 21, 4608475692857776490, 21, 4454680826038933794, 4607451498481264626, 13, 4590008054746949882, 21, 21, 3664056535076349874, 3833733171155929274, 13, 3474985488090142898, 0, 3969256075508586730, 2443, 4510417070768265906, 2443, 4230077306497931738, 2443, 4185902346951965658, 2443, 21, 21, 4284524649129188510, 4608493516769909854, 13, 3979141382871150022, 3217885596974323986, 2443, 3146847962248780434, 2443, 3262754149850159594, 2435, 3147018682870275334, 2443, 5, 3443285230889212634, 3602726805670207262, 3407097623495056406, 3555698878965619726, 3345282120552767486, 3282566079432105982, 3030267246885071306, 0, 3619992506111642638, 3354403787856783834, 3110676730040642678, 2451, 2156209273501653634, 3029836321933512182, 17, 3602876559395288086, 17, 2085162998290271614, 2443, 17, 1679083482597456418, 2408833533249424390, 2255614096838134966, 17, 2947922623747250978, 0, 4184763752350374618, 2435, 3582305647407426598, 2447, 4031412202745273306, 2435, 13, 2447, 13, 4518126382752619838, 3537577513282669966, 4013723224286498062, 13, 3307569737294158658, 2435, 2804691441111744374, 2435, 3343219362260590046, 2435, 2290854472938458878, 2435, 3501531915708538286, 3726588665741188654, 3011720821339037694, 2876802025077133310, 3546373607821320150, 3600188104721825766, 13, 2525208778243239934, 13, 0, 13, 2451, 13, 13, 13, 1742677925182549630, 2443, 13, 1525890554724195010, 13, 2447, 1381731222974659410, 13, 2075373084137475422, 13, 13, 4331231746742820230, 2976286085570989246, 3290363319219973670, 13] ++ suffix502
private def suffix179 : List ℕ := [0, 4192857914430379538, 17, 4607206259975996698, 4174843558074680578, 17, 3985691566791223090, 3706468887523714754, 21, 21, 4445057993949047522, 3976684400835340802, 4049218230848329322, 4039736325720167842, 0, 3878248158526232178, 3905023628894909810, 4166495998014961138, 4274213210863399994, 3806032071605425874, 3814793143464613346, 4031185458536543890, 4084868246179759378, 21, 21, 21, 21, 4184263719372601546, 4238008002357409786, 4607592824286828962, 4607285201381972082, 3473518254490654402, 3644299090889569618, 3500830148867921498, 3788652005220684774, 3545254671142672114, 3527011771783443914, 2435, 2455, 5, 3644619726790858738, 3537139973595601170, 3771089917413693482, 3599557007356467442, 3788334538342537274, 3662915067474614698, 2463, 0, 3940762335233127514, 4246901608141898390, 3949664195491955166, 3796541405020775666, 17, 3904627727107015670, 3670440717922304838, 21, 21, 21, 4102785827326523194, 17, 4373001546843285322, 4075764220151309930, 3653025055686153198, 13, 4049280950323286070, 3508998459096653830, 3517732108393772170, 3490367703520305966, 2455, 3490315403343609862, 3878389359468091122, 4282974892514612578, 4211981358471321226, 4607630305271477230, 4039982230162962218, 3940656953730635298, 2463, 4265313463805941550, 3661503699085752314, 3472282385923737418, 0, 3733815993274545962, 3733578653382075978, 3895883715151140642, 3868598466441061858, 3661599914943661954, 17, 3769597975703422906, 3607389498924377770, 4094024420669470986, 4084771093968861258, 4544225448141748786, 4318957844818880754, 4012792321221081434, 3877605382126962834, 4273921311900662418, 4003705716167125330, 3441486972781467474, 3423235277329225274, 2435, 2435, 3333224488065775538, 3296949589421090474, 2435, 2435, 3734282168881387874, 3850980115538417818, 3842614489463659154, 2463, 3715968480013711826, 3715669601829845234, 3986131036852591586, 2463, 0, 17, 3643418716682536186, 17, 3431749353715467722, 17, 17, 17, 4039734976799434714, 3796540837129717514, 17, 3769518844488370258, 17, 3386933998995457298, 17, 2463, 2467, 3251649899335665050, 17, 2467, 2467, 3868651681168766866, 3652426285404210874, 2463, 2463, 3616397102014257146, 17, 2463, 2467, 3842641624655993162, 4310075242052589914, 0, 21, 21, 21, 21, 21, 21, 21, 5, 3761677634304481858, 3690252954687773642, 3915195553121573834, 21, 0, 21, 17, 21, 21, 21, 21, 21, 3986457539561658882, 4346103618449971642, 4320084276038081514, 4607787195469052786, 21, 21, 3994919218226141970, 3742498105573808730, 4472502121912082038, 0, 4192857295627868618, 17, 4535130304122399570, 4219878669169723978, 17, 4192856629371841346, 17, 21, 21, 1, 4382007512448830894, 4238043143502568098, 4066757038570011074, 2463, 2463, 4021720613042797250, 17, 2463, 2467, 4121538547171728550, 4454206862631378214, 4392215695841148926, 4454918829239754750, 1, 1, 4202734348992651262, 4265362702816325630] ++ suffix381
private def suffix111 : List ℕ := [0, 4094288595517945586, 3914983847032706986, 4292675153555035778, 3886814831576029210, 3662548711873935586, 3977123644325505050, 3590646728451168162, 3352711810812745802, 0, 5, 3851446317058406242, 3788830993612281946, 4040702856922142546, 3779423606744889458, 3797244628647073706, 3923635251196246226, 3968425128664299474, 21, 21, 4040491458556336490, 3986944795271502514, 4256813353168542290, 5, 5, 3343432576709695418, 5, 3432967947889416178, 3298325842442066178, 3415199710976153634, 5, 5, 5, 3492015621460204082, 3450546639356524762, 3154262563869620690, 0, 3725230714426579130, 3734035749570942970, 3842394304115235146, 3869160986980808786, 3662030614263593234, 3661819662650128466, 3752154936692644298, 3760889637452642522, 4067266559666772418, 4220775292072893330, 4436534718061755162, 1, 13, 4310240130981493658, 3396912444830914826, 3459703509631473730, 3361112097013373346, 3491386804769151162, 3369666357858842994, 3351449812418861218, 3351814291933256306, 2435, 5, 3572508695004715498, 3473948051431758666, 3608818623142959874, 3698235384656829074, 3581752542595390566, 3770521114271292494, 3699462532986051098, 3798065873000864918] ++ suffix179
private def suffix101 : List ℕ := [0, 21, 21, 21, 4609920848743912038, 4609516970140885190, 3237250287046165786, 9, 21, 21] ++ suffix111
private def suffix87 : List ℕ := [0, 21, 4610208478519387274, 3520066267543246626, 0, 21, 21, 4159365809749104922, 21, 5, 3281121199077201762, 3128807613513341258, 3291601751026702218, 3873092570600531266] ++ suffix101
private def suffix77 : List ℕ := [0, 21, 21, 21, 3941813691116164522, 4607357464164176846, 4293481532758168618, 4608113952856650350, 21, 21] ++ suffix87
private def suffix71 : List ℕ := [0, 21, 21, 5, 5, 3690473647786432066] ++ suffix77
private def suffix70 : List ℕ := [4607661984483554970] ++ suffix71
private def suffix69 : List ℕ := [3573210487906895626] ++ suffix70
private def suffix68 : List ℕ := [3922641437700777794] ++ suffix69
private def suffix67 : List ℕ := [4076554327661512378] ++ suffix68
private def suffix66 : List ℕ := [21] ++ suffix67
private def suffix65 : List ℕ := [4609302354038719406] ++ suffix66
private def suffix64 : List ℕ := [4607259474000430114] ++ suffix65
private def suffix63 : List ℕ := [4608894587964266702] ++ suffix64
private def suffix62 : List ℕ := [0] ++ suffix63
private def suffix59 : List ℕ := [0, 3173033069897004882, 3047309730647062330] ++ suffix62
private def suffix37 : List ℕ := [0, 0, 0, 4179056317586882566, 6721883985861670, 7512506422185222, 5143955112844958, 6599099393436806, 0, 21, 0, 0, 0, 5931748636723426, 6476624541666066, 212117782665288734, 5373612724563350, 5482382613212482, 806267426235760638, 1170943250737900870, 0, 4273942432389281674] ++ suffix59
private def suffix13 : List ℕ := [113797178224173054, 7055680077827582, 746366092228160870, 0, 0, 1567883923142963454, 5618465209407226, 0, 0, 0, 0, 2468499510832463878, 0, 1459173902414366042, 454871124970396082, 1783433371332970634, 17, 0, 0, 3527171694714163598, 2522024002379540226, 0, 0, 0] ++ suffix37
private def suffix3 : List ℕ := [2550482640443392006, 2999403797495621226, 2350886241608525162, 2188757501433430766, 3968858751320803450, 0, 17, 0, 0, 0] ++ suffix13
private def suffix1 : List ℕ := [4463185985197255026, 4192856534435387162] ++ suffix3
private def suffix0 : List ℕ := [166640508308696150] ++ suffix1

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_8.v).add v.v) T1_9 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix0 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix0 = some suffix1 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix1 = some suffix1 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1 = some suffix1 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix1 = some suffix1 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix1 = some suffix3 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3 = some suffix13 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix13 = some suffix37 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix37 = some suffix59 := by decide +kernel

private noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add v.v) T1_9 T2_8 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add v.v) T1_9 T2_8 T3_9 T4_0 v

private theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix59 = some suffix62 := by decide +kernel

private theorem ok_root_9_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.l suffix63 = some suffix64 := by decide +kernel

private theorem ok_root_9_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.l T5_4.r suffix64 = some suffix65 := by decide +kernel

private theorem ok_root_9_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.l suffix65 = some suffix66 := by decide +kernel

private theorem ok_root_9_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.r suffix66 = some suffix67 := by decide +kernel

private theorem ok_root_9_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.l suffix67 = some suffix68 := by decide +kernel

private theorem ok_root_9_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.r suffix68 = some suffix69 := by decide +kernel

private theorem ok_root_9_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.l suffix69 = some suffix70 := by decide +kernel

private theorem ok_root_9_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.r suffix70 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.l suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.r suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.l suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.r suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.l suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.r suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.l suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.r suffix71 = some suffix71 := by decide +kernel

private theorem ok_root_9_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.l suffix71 = some suffix77 := by decide +kernel

private theorem ok_root_9_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.r suffix77 = some suffix87 := by decide +kernel

private theorem ok_root_9_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.l suffix87 = some suffix101 := by decide +kernel

private theorem ok_root_9_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.r suffix101 = some suffix111 := by decide +kernel

private theorem ok_root_9_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.l suffix111 = some suffix179 := by decide +kernel

private theorem ok_root_9_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.r suffix179 = some suffix381 := by decide +kernel

private theorem ok_root_9_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.l suffix381 = some suffix502 := by decide +kernel

private theorem ok_root_9_0_4_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l suffix503 = some suffix520 := by decide +kernel

private theorem ok_root_9_0_4_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r suffix520 = some suffix521 := by decide +kernel

private theorem ok_root_9_0_4_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l suffix521 = some suffix522 := by decide +kernel

private theorem ok_root_9_0_4_b23_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r suffix522 = some suffix523 := by decide +kernel

private theorem ok_root_9_0_4_b23_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l suffix523 = some suffix524 := by decide +kernel

private theorem ok_root_9_0_4_b23_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r suffix524 = some suffix525 := by decide +kernel

private theorem ok_root_9_0_4_b23_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l suffix525 = some suffix526 := by decide +kernel

private theorem ok_root_9_0_4_b23_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r suffix526 = some suffix527 := by decide +kernel

private theorem ok_root_9_0_4_b23_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l suffix527 = some suffix528 := by decide +kernel

private theorem ok_root_9_0_4_b23_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r suffix528 = some suffix529 := by decide +kernel

private theorem ok_root_9_0_4_b23_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l suffix529 = some suffix529 := by decide +kernel

private theorem ok_root_9_0_4_b23_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r suffix529 = some suffix529 := by decide +kernel

private theorem ok_root_9_0_4_b23_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l suffix529 = some suffix530 := by decide +kernel

private theorem ok_root_9_0_4_b23_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r suffix530 = some suffix531 := by decide +kernel

private theorem ok_root_9_0_4_b23_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l suffix531 = some suffix532 := by decide +kernel

private theorem ok_root_9_0_4_b23_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r suffix532 = some suffix533 := by decide +kernel

private theorem ok_root_9_0_4_b23_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.l suffix533 = some suffix566 := by decide +kernel

private theorem ok_root_9_0_4_b23_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_4.r.r suffix566 = some suffix599 := by decide +kernel

private theorem ok_root_9_0_4_b23_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.l suffix599 = some suffix628 := by decide +kernel

private theorem ok_root_9_0_4_b23_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_4.r.r suffix628 = some suffix648 := by decide +kernel

private theorem ok_root_9_0_4_b23_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.l suffix648 = some suffix681 := by decide +kernel

private theorem ok_root_9_0_4_b23_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_4.r.r suffix681 = some suffix714 := by decide +kernel

private theorem ok_root_9_0_4_b23_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.l suffix714 = some suffix746 := by decide +kernel

private theorem ok_root_9_0_4_b23_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_4.r.r suffix746 = some suffix778 := by decide +kernel

private theorem ok_root_9_0_4_b23_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.l suffix778 = some suffix793 := by decide +kernel

private theorem ok_root_9_0_4_b23_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_4.r.r suffix793 = some suffix810 := by decide +kernel

private theorem ok_root_9_0_4_b23_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.l suffix810 = some suffix811 := by decide +kernel

private theorem ok_root_9_0_4_b23_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_4.r.r suffix811 = some suffix812 := by decide +kernel

private theorem ok_root_9_0_4_b23_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.l suffix812 = some suffix839 := by decide +kernel

private theorem ok_root_9_0_4_b23_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_4.r.r suffix839 = some suffix872 := by decide +kernel

private theorem ok_root_9_0_4_b23_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.l suffix872 = some suffix873 := by decide +kernel

private theorem ok_root_9_0_4_b23_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_9.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_4.r.r suffix873 = some suffix897 := by decide +kernel

private theorem ok_root_9_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.r suffix502 = some suffix897 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.r suffix503 = some suffix897
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix527)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix521)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix520)
            · exact ok_root_9_0_4_b23_b0
            · exact ok_root_9_0_4_b23_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
            · exact ok_root_9_0_4_b23_b2
            · exact ok_root_9_0_4_b23_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix525)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix524)
            · exact ok_root_9_0_4_b23_b4
            · exact ok_root_9_0_4_b23_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
            · exact ok_root_9_0_4_b23_b6
            · exact ok_root_9_0_4_b23_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix528)
            · exact ok_root_9_0_4_b23_b8
            · exact ok_root_9_0_4_b23_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
            · exact ok_root_9_0_4_b23_b10
            · exact ok_root_9_0_4_b23_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix530)
            · exact ok_root_9_0_4_b23_b12
            · exact ok_root_9_0_4_b23_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix532)
            · exact ok_root_9_0_4_b23_b14
            · exact ok_root_9_0_4_b23_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix778)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix648)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix599)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_9_0_4_b23_b16
            · exact ok_root_9_0_4_b23_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix628)
            · exact ok_root_9_0_4_b23_b18
            · exact ok_root_9_0_4_b23_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix714)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix681)
            · exact ok_root_9_0_4_b23_b20
            · exact ok_root_9_0_4_b23_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix746)
            · exact ok_root_9_0_4_b23_b22
            · exact ok_root_9_0_4_b23_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix812)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix810)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix793)
            · exact ok_root_9_0_4_b23_b24
            · exact ok_root_9_0_4_b23_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix811)
            · exact ok_root_9_0_4_b23_b26
            · exact ok_root_9_0_4_b23_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix872)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix839)
            · exact ok_root_9_0_4_b23_b28
            · exact ok_root_9_0_4_b23_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
            · exact ok_root_9_0_4_b23_b30
            · exact ok_root_9_0_4_b23_b31

private theorem ok_root_9_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.l suffix897 = some suffix897 := by decide +kernel

private theorem ok_root_9_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.r suffix897 = some suffix897 := by decide +kernel

private theorem ok_root_9_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.l suffix897 = some suffix897 := by decide +kernel

private theorem ok_root_9_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.r suffix897 = some suffix897 := by decide +kernel

private theorem ok_root_9_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.l suffix897 = some suffix897 := by decide +kernel

private theorem ok_root_9_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.r suffix897 = some suffix899 := by decide +kernel

private theorem ok_root_9_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.l suffix899 = some suffix899 := by decide +kernel

private theorem ok_root_9_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.r suffix899 = some suffix904 := by decide +kernel

private theorem ok_root_9_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_9 T2_8 T3_9 T4_0 T5_4 suffix62 = some suffix904 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_8 T3_9 T4_0 T5_4 suffix63 = some suffix904
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix67)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix65)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix64)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix66)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix69)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix68)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix70)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix71)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix77)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix101)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix381)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix179)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix502)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

private theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix904 = some suffix1015 := by decide +kernel

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix1015 = some suffix1016 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix1016 = some suffix1016 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix1016 = some suffix1016 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix1016 = some suffix1016 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix1016 = some suffix1016 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix1016 = some suffix1016 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix59 = some suffix1016 := by
  have h12 : allH [] run_root_9_0 suffix1016 = some suffix1016 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

private theorem ok_root_9_1 : run_root_9 T4_1 suffix1016 = some suffix1037 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix1037 = some suffix1038 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix1038 = some suffix1046 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix59 = some suffix1046 := by
  have h12 : allH [] run_root_9 suffix1046 = some suffix1046 := rfl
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

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_8.v).add T3_10.v).add v.v) T1_9 T2_8 T3_10 v L5

private noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_10.v).add T4_0.v).add v.v) T1_9 T2_8 T3_10 T4_0 v

private theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix1046 = some suffix1046 := by decide +kernel

private theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix1046 = some suffix1046 := by decide +kernel

private theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix1046 = some suffix1046 := by decide +kernel

private theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix1046 = some suffix1047 := by decide +kernel

private theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix1047 = some suffix1295 := by decide +kernel

private theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix1295 = some suffix1326 := by decide +kernel

private theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix1326 = some suffix1327 := by decide +kernel

private theorem ok_root_10_0_7 : run_root_10_0 T5_7 suffix1327 = some suffix1327 := by decide +kernel

private theorem ok_root_10_0_8 : run_root_10_0 T5_8 suffix1327 = some suffix1327 := by decide +kernel

private theorem ok_root_10_0_9 : run_root_10_0 T5_9 suffix1327 = some suffix1327 := by decide +kernel

private theorem ok_root_10_0_10 : run_root_10_0 T5_10 suffix1327 = some suffix1327 := by decide +kernel

private theorem ok_root_10_0_11 : run_root_10_0 T5_11 suffix1327 = some suffix1327 := by decide +kernel

private theorem ok_root_10_0 : run_root_10 T4_0 suffix1046 = some suffix1327 := by
  have h12 : allH [] run_root_10_0 suffix1327 = some suffix1327 := rfl
  have h11 := prepend (f := run_root_10_0) ok_root_10_0_11 h12
  have h10 := prepend (f := run_root_10_0) ok_root_10_0_10 h11
  have h9 := prepend (f := run_root_10_0) ok_root_10_0_9 h10
  have h8 := prepend (f := run_root_10_0) ok_root_10_0_8 h9
  have h7 := prepend (f := run_root_10_0) ok_root_10_0_7 h8
  have h6 := prepend (f := run_root_10_0) ok_root_10_0_6 h7
  have h5 := prepend (f := run_root_10_0) ok_root_10_0_5 h6
  have h4 := prepend (f := run_root_10_0) ok_root_10_0_4 h5
  have h3 := prepend (f := run_root_10_0) ok_root_10_0_3 h4
  have h2 := prepend (f := run_root_10_0) ok_root_10_0_2 h3
  have h1 := prepend (f := run_root_10_0) ok_root_10_0_1 h2
  have h0 := prepend (f := run_root_10_0) ok_root_10_0_0 h1
  exact h0

private theorem ok_root_10_1 : run_root_10 T4_1 suffix1327 = some suffix1339 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix1339 = some suffix1339 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix1339 = some suffix1340 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix1340 = some suffix1343 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix1046 = some suffix1343 := by
  have h12 : allH [] run_root_10 suffix1343 = some suffix1343 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix1343 = some suffix1343 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_8.v) T1_9 T2_8 L3 L4 L5 suffix0 = some suffix1343 := by
  have h12 : allH [] run_root suffix1343 = some suffix1343 := rfl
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
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_9 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab09_08
