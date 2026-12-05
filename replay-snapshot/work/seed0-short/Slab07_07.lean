import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix1428 : List ℕ := []
private def suffix1417 : List ℕ := [17, 0, 0, 118251993385925010, 0, 0, 0, 0, 564955469194436246, 0, 0] ++ suffix1428
private def suffix1401 : List ℕ := [2729187940560079298, 3724481349758200298, 0, 0, 3697461319253813250, 3460734845899614122, 0, 0, 0, 1891517132994609142, 1441921854716157950, 0, 0, 2405665623007248382, 0, 2108630520588623870] ++ suffix1417
private def suffix1388 : List ℕ := [2981925162872785418, 2992122990606870802, 3289219828319864754, 2765638512585055542, 3431748138599648218, 3423566955567917682, 2109822391403149770, 5, 7012257531443882, 2153935809056194558, 2580568822252236702, 0, 17] ++ suffix1401
private def suffix1382 : List ℕ := [5, 1188955923568250782, 1793867561608503094, 5, 5, 2747578694076411902] ++ suffix1388
private def suffix1293 : List ℕ := [0, 0, 0, 1756411210926882590, 0, 17, 1504209297114844198, 17, 0, 1, 1, 1, 1, 589978734748474646, 0, 653029490736073862, 5134920391716478, 17, 4967683299609638, 1468179726402637526, 17, 5667649685068950, 6537681603955926, 21, 21, 1, 5336276701429366, 1121401859395051366, 0, 2108816023070465958, 1999877587811749286, 2181334819287235934, 2323862432774122958, 0, 871562606786846718, 1345275513903521654, 1, 494934944352198654, 1381527572214865822, 0, 6211428761005926, 610713331234012918, 5903617188228286, 529191338673646718, 1379030280594903038, 1641324577975037878, 932742806494539374, 1325694509775711638, 7258240045878646, 8053380674449046, 21, 7582953074920622, 21, 1, 908275776898133830, 6404027477470942, 610677562110332382, 1, 6817907914624766, 1245535576155270718, 5877262882664326, 1244163385611276118, 1794543722002509070, 2137054788780277094, 0, 17, 5178222034730590, 977286714549804790, 0, 1756558628114066846, 9, 2233790551770295606, 2450745653771152598, 14962497541550078, 1182133337626496518, 5789284546563806, 1095337889898352470, 1767275833650687230, 572287839210450942, 1095711973286194982, 0, 13, 3009899894332271186, 0, 3544513234363591666, 3062453191450209366, 3197561459485854658, 0, 0] ++ suffix1382
private def suffix1280 : List ℕ := [0, 0, 4117668155515002142, 4609267754684038654, 3519135304283720234, 4177407916489841894, 3074944160124455666, 2696532518866848838, 0, 3493667417200208834, 3263888500696554726, 2607157579290979574, 2454458305910177566] ++ suffix1293
private def suffix1279 : List ℕ := [17] ++ suffix1280
private def suffix1277 : List ℕ := [3553345293127739762, 3481288124131740274] ++ suffix1279
private def suffix1276 : List ℕ := [4264913416125159346] ++ suffix1277
private def suffix1262 : List ℕ := [0, 2251805443866135058, 5220807181311750, 1504760835190587094, 0, 2495772656291769114, 2658733473264634538, 2693904651356908458, 2721678314872900306, 1344139778608163998, 1974986773866179458, 1974406231777348654, 13, 0] ++ suffix1276
private def suffix1261 : List ℕ := [0] ++ suffix1262
private def suffix1260 : List ℕ := [13] ++ suffix1261
private def suffix1259 : List ℕ := [2919739939785379274] ++ suffix1260
private def suffix1258 : List ℕ := [3271412737369788414] ++ suffix1259
private def suffix1257 : List ℕ := [13] ++ suffix1258
private def suffix1256 : List ℕ := [1921172276714163146] ++ suffix1257
private def suffix1177 : List ℕ := [0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1686782786271013082, 13, 0, 592812946927954394, 1115815194503547266, 646469698479507154, 9, 204590247451167750, 574729163220470698, 348626262100764794, 9, 2136852477644155802, 13, 1434035850033789034, 13, 1496071528349143038, 1614417510034685950, 1041392847584266874, 1199919871435901498, 134461483892992498, 13, 7894819711055658, 13, 7486981913045858, 8247109830036410, 7205524469139626, 7785521357220042, 1606395291297680154, 13, 13, 13, 520500479891673086, 1007711210555493982, 6799938166721322, 349908588910930658, 1534188164587621378, 591862951702211394, 1272636338933525170, 13, 13, 13, 2091411861020216614, 13, 1766809640771554250, 13, 13, 13, 13, 7921009401826766, 917850324044074102, 7433049984609226, 683377270746131306, 13, 13, 1371838674641718638, 13, 1105818433933421622, 13] ++ suffix1256
private def suffix1176 : List ℕ := [1957640878211853390] ++ suffix1177
private def suffix1103 : List ℕ := [0, 2624978464080760262, 13, 0, 13, 13, 13, 2759963307733896398, 13, 2111110710789581306, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2147333982978007038, 0, 2462291287811219454, 2661148265327632350, 1282404399512112894, 1805200188165291190, 1, 1, 979508664203468798, 1363131956325261030, 1, 1, 3019874662769610638, 13, 1, 1, 1814691789182738430, 2076155276696428238, 756389239982910886, 1355376786616609830, 1, 188110422028369918, 450153992019050494, 1, 1, 2273222704257404478, 13, 1, 1, 1867995496250760638, 13, 13, 2587300400417492782, 13, 1914025612102315550, 13, 1499034577235414086, 13, 1, 1751896369830502118, 359870342646059006, 1175065675670375942, 13, 1, 13] ++ suffix1176
private def suffix1102 : List ℕ := [13] ++ suffix1103
private def suffix1098 : List ℕ := [0, 13, 13, 13] ++ suffix1102
private def suffix1097 : List ℕ := [2649831827050531602] ++ suffix1098
private def suffix1096 : List ℕ := [2757122171739622394] ++ suffix1097
private def suffix1095 : List ℕ := [3162714418578402486] ++ suffix1096
private def suffix1094 : List ℕ := [13] ++ suffix1095
private def suffix1093 : List ℕ := [13] ++ suffix1094
private def suffix1092 : List ℕ := [2541982930580491082] ++ suffix1093
private def suffix1016 : List ℕ := [0, 3535911111526229978, 3482777942257895434, 9, 2981503268235414010, 9, 4165834113189964122, 3670438566639044530, 17, 0, 13, 9, 9, 2613337645125945026, 9, 9, 13, 13, 13, 4003968357964761274, 13, 2990940604171347442, 9, 13, 13, 13, 9, 1992983580953388818, 13, 1605428220846400778, 9, 13, 13, 13, 13, 13, 13, 13, 2424326390786369394, 9, 0, 2288362857388525770, 9, 9, 9, 3314655505554082418, 3634770907807791858, 9, 9, 17, 1568802032530049338, 1767769111231179034, 9, 9, 1234811339639139114, 9, 9, 3080695413382892718, 2929072596351118154, 2162498441348466698, 9, 2476986464547642710, 2585749347899833910, 1855551203310438882, 9, 2307866333944130402, 1811305708652996970, 9, 3171976704480971258, 13, 13, 13, 3098586503197027662, 2964863898791480282, 2630194953676466906, 2712288486091721346] ++ suffix1092
private def suffix1015 : List ℕ := [2587599468934192166] ++ suffix1016
private def suffix956 : List ℕ := [0, 4546094015199583454, 4256803255777045130, 3771553589916072458, 3634630664239758622, 4607653017424644938, 3529414739468492182, 0, 13, 13, 13, 13, 4582025960328535758, 4204585377010294070, 3779725160535395018, 3465590290064038370, 13, 13, 13, 4608731327495019926, 4608022650383944718, 13, 13, 13, 13, 13, 3511391544698355134, 13, 2677838586650118698, 13, 13, 13, 13, 13, 13, 13, 13, 2983944010340507302, 0, 3451122927662013926, 3197773331138878822, 3127021338212965390, 2585399290079747350, 4228886203380301342, 3100729883207147414, 3092346794458226198, 2307426984457764862, 2524839500073410006, 1, 1910588949223448222, 2127680270147525950, 1, 3914618270603018238, 3834639168018194190, 1, 2731864268134686190, 3492101713356163930, 13, 3752171398262558702] ++ suffix1015
private def suffix955 : List ℕ := [13] ++ suffix956
private def suffix949 : List ℕ := [0, 3644907442382833186, 13, 13, 13, 13] ++ suffix955
private def suffix940 : List ℕ := [0, 13, 4150278169717787058, 3798452041670502362, 21, 13, 13, 13, 13] ++ suffix949
private def suffix939 : List ℕ := [0] ++ suffix940
private def suffix938 : List ℕ := [1775170326229303094] ++ suffix939
private def suffix937 : List ℕ := [2730448197329993726] ++ suffix938
private def suffix825 : List ℕ := [0, 0, 5, 5, 1676268409353926394, 5, 5, 5, 3098772181190965514, 1159581227531892554, 5, 0, 1948246650765661634, 13, 5, 13, 1915, 1177185534929775374, 1015008352142357650, 862668155908797626, 13, 13, 13, 2793419248360061250, 2515207622344407298, 2153873304316802642, 13, 1579602391852545602, 13, 683113490512082802, 971796762449975234, 5, 557258889271940482, 5, 13, 2137142747528419642, 13, 5, 13, 1235613583295592610, 0, 1981591294516992186, 1324065431672338754, 5, 1004309695713441370, 17, 1351087789477104242, 17, 2666137698849254002, 17, 17, 17, 1067404576061126962, 167581070995225018, 320817627964372586, 4634860852354010, 21, 2062804366380760078, 5, 1846483305074855054, 0, 4553846449396338, 316030865986428926, 482639145931994706, 519648123206915746, 499907366148615098, 5328778680921174, 193662313036679274, 221747568058075250, 2422942512004078554, 2126336748554329486, 1783431348748974146, 1378854032964696170, 2116699042936466494, 1720381735207530126, 17, 1103388432566766218, 6668884718852554, 6324982274977490, 6466601041491634, 7231307209086714, 5896194264443754, 6748745511414602, 21, 21, 1415283092964244814, 1380590787165838398, 1068611853891926130, 727304959527000242, 968280888530800566, 591301275847864318, 391819836884859650, 5692433362017082, 788136638319073706, 86215962318699330, 2945719629911161778, 2631738262543244066, 2334184028455131602, 2260813234220358726, 1945559470217543678, 17, 1576264696610765966, 655389157606030074, 620221321811770290, 6080301310270582, 7055663174794478, 5, 6677500456581914, 1948141096667405258, 1288809477956435574, 844064365425025022, 411243744537279998] ++ suffix937
private def suffix822 : List ℕ := [0, 5, 1603288951260830202] ++ suffix825
private def suffix681 : List ℕ := [0, 0, 9, 9, 3520074476192820358, 3325365509672668446, 3316824073851104798, 9, 9, 9, 2813010150739119422, 0, 3601596726451449150, 13, 3646864973082185070, 13, 1, 3389514376700882774, 3462279356365103102, 4078590627500125454, 13, 1, 1, 9, 13, 3039275027961990318, 13, 2795593345388990006, 2868402279530467174, 0, 3591199701551438594, 3798487257904577974, 5, 1915, 3306537421019827510, 1923, 2801245669438626450, 1915, 4239989940797086750, 3834331302865942978, 4005029824973721062, 3940656022421961626, 4354985912258403846, 2912026996797414018, 2750754062914157402, 2092942387893499962, 2641108336735251518, 2389662500047801726, 2064110705535089258, 1470681237910715186, 5, 3325874609326730486, 3262383460706016518, 0, 1911, 13, 1923, 13, 1911, 1911, 1919, 1911, 13, 13, 13, 13, 4167800637291188054, 3979440448989925150, 3671911445340273958, 2455917556539359230, 2534932858996157154, 13, 1994166653230061658, 13, 2156595691708247870, 2147983930947612134, 1923, 1471986591251327594, 13, 13, 13, 13, 3335523154572783118, 3282134572516658782, 2812964165364497510, 13, 1, 1, 0, 2972383901766463286, 2648880613127024638, 2368901114975931250, 1919, 17, 1711376102449810774, 1, 3287634626728185246, 1, 2361147327405952542, 1983495422913581030, 1513217502467399134, 473896676339711998, 554294363025477630, 2873927604634746806, 0, 1919, 1911, 1919, 1911, 1, 1058450879588601854, 924445963350450174, 1, 1, 3305938488974929918, 3090895099079225342, 1, 1, 1389023623446315006, 1705893640067641342, 61125529460117502, 8396186547638222, 213167801578000382, 97111283112095742, 2478722598887428094, 2281610044655267838, 3862346995605974846, 3860284406342090510, 3100534835281456334, 2864295694560313214, 2649278427020357630, 9, 1787723112685752014, 908399984137625118, 954178186347855358, 1, 1, 6705088646512622, 61820154411569150, 2362956046398406022, 1] ++ suffix822
private def suffix677 : List ℕ := [0, 9, 2450563289646627690, 1783433360353590406] ++ suffix681
private def suffix674 : List ℕ := [0, 13, 13] ++ suffix677
private def suffix666 : List ℕ := [0, 3236751929106074434, 3048061741681773450, 2902974585470900698, 2606097650821147050, 13, 2391407017096539302, 13] ++ suffix674
private def suffix663 : List ℕ := [0, 9, 5] ++ suffix666
private def suffix662 : List ℕ := [2774222652190780438] ++ suffix663
private def suffix661 : List ℕ := [3616395893213408462] ++ suffix662
private def suffix660 : List ℕ := [3464257681213975026] ++ suffix661
private def suffix659 : List ℕ := [4383009596192557722] ++ suffix660
private def suffix552 : List ℕ := [0, 3107490265677105010, 3359691063817668506, 17, 3035432131324864010, 2747202381843294546, 17, 3679446490782673122, 17, 0, 3143519053871904194, 3125504063181468938, 2684151463453397798, 17, 2738195465599952706, 17, 17, 17, 17, 5, 2658043778169828594, 5, 2621101900647577394, 2359892616007833338, 5, 1963575875219461282, 3751890386344212170, 17, 3287633915119032482, 17, 0, 3242596490530485158, 2964626404583732330, 2504490666902172326, 2379167919251051294, 2666137442623137530, 2639387802892592810, 2260813536767882466, 2135319196810003658, 4057748142172919458, 13, 3386712107582739554, 13, 17, 3616396053238548634, 17, 2999403076666770986, 2442631059636884698, 13, 1992122001916949246, 13, 1990605105610462842, 1829332326344960722, 1639914201188865114, 1568731341664867522, 3406005554906781434, 13, 13, 13, 3395719383261477106, 3261463756876626186, 2729186819609155098, 2576644012940957138, 2386913990739932818, 2333212662537033442, 0, 17, 17, 2134713536338290874, 17, 17, 17, 0, 17, 2296842814637295810, 17, 9, 17, 17, 9, 17, 17, 17, 17, 1391618378592623954, 1423503602439196094, 1405129994198341234, 1279837912756381322, 1684354016330254914, 1261015510361262882, 17, 1031560353183623226, 2855288806467619378, 2882309717619895082, 17, 2251805822049691666, 17, 17, 17, 17, 1720381237843847450, 3332669439080561066, 3544548418539051666, 3143517177982040266, 17, 2837273557974133626, 17] ++ suffix659
private def suffix549 : List ℕ := [0, 2693159485852342202, 17] ++ suffix552
private def suffix346 : List ℕ := [0, 4598181878155635682, 4608120501952150662, 0, 17, 17, 17, 17, 17, 4327965763485919770, 17, 3652425837332441010, 17, 17, 17, 17, 17, 17, 17, 0, 4373001889128163778, 4607514095947786730, 3742497976235394970, 4075763945340462946, 17, 4156829596908190506, 17, 3544339987960293594, 21, 17, 21, 4607487423689812610, 4608190531604228738, 3940655664156051338, 4589172950391023426, 3976685516880038826, 4553145840013114622, 3350685100627814690, 3598382694042921322, 4607698529469508322, 4608181893896768234, 4391015514561210618, 4607521942912829714, 17, 4607487878737472662, 17, 4102785645449701994, 17, 3161533624626801490, 17, 4309950270615521946, 0, 4338367322056682782, 4518871569007963614, 4607822334791855262, 4608353966061546766, 1, 4327966792838819342, 4607418341711163278, 4608336348139416694, 9, 3943017575324683558, 4077281276655357022, 4221914798564117830, 1, 3923469340914765326, 4022983492644515662, 4518853332577701102, 1, 0, 4609409307959598670, 4609892668142181974, 4608977909122010438, 4609619448697023830, 1, 1, 4608103870324326390, 4599848136071036926, 4608775732076424366, 13, 1, 1, 4114602480872238566, 4376373603622354638, 4492842370682556014, 4178152986588409246, 1, 1, 4041665784564367358, 4024363234311602174, 4609399743043235190, 13, 1, 1, 0, 4345980135488047730, 1875, 3616396979697948602, 1899, 3625405028675685162, 1899, 17, 1899, 17, 4607777582038297402, 17, 4427044113475430722, 17, 17, 17, 4607584058413063082, 1875, 3715581002593073074, 1899, 3733491307296230574, 1899, 3062454766420248962, 1899, 4607891982024362874, 4608405896528940010, 4526123244356008298, 4607679652737776082, 17, 4607461394422631982, 17, 3931648660909886282, 0, 1887, 1887, 1887, 1887, 1899, 1903, 1899, 1903, 4608287218793122674, 13, 4607574323797838202, 13, 4607452573460933990, 4608076555167698326, 4003706289977993946, 4562151798023752706, 1911, 1911, 1911, 1911, 1911, 1911, 1899, 1911, 4609038485341908038, 13, 3969228186271742346, 13, 4608120405874290382, 4608880516636561190, 4436050724126469374, 4094959540232309910, 3161780840503324670, 3054973182378745854, 0, 17, 17, 17, 3152527621583875270, 3161534726390845078, 17, 1796942940697329494, 1, 17, 1, 17, 0, 3431750528710524390, 3670731219546414950, 2810253566165977818, 2900325275752471522, 17, 2522023692868435030, 1, 1, 17, 3688454848955845726, 1911, 1911, 1899, 1911, 1, 1, 2080671032021322982, 1837476584014356254, 1, 1, 3463274849820863750, 3850583644990418830, 1, 1, 4608713382246092342, 4039734459337063354, 4103469760357461134, 17, 3472281036025515526] ++ suffix549
private def suffix340 : List ℕ := [0, 4003707379851242074, 17, 3689097468108803018, 3116497961571498394, 17] ++ suffix346
private def suffix331 : List ℕ := [0, 13, 3904626480792220930, 4175237085050033394, 17, 4391269129071384402, 3508933158001178050, 3055252549997197066, 13] ++ suffix340
private def suffix329 : List ℕ := [0, 3589375425386837330] ++ suffix331
private def suffix211 : List ℕ := [0, 4609109301454890818, 13, 4608519611975152906, 13, 4608335971042511146, 4608985976358627754, 0, 21, 21, 4418037052406592650, 4607416321330000878, 17, 4607285336880793658, 17, 4030727939894756914, 21, 17, 4608234287927678642, 4608713073961899682, 4607600738149839814, 4347095149281276902, 4607381947322058842, 4607865178647365730, 4066756556131374618, 4427043757933090162, 21, 13, 17, 21, 17, 4607354971245066098, 0, 21, 21, 4607934715586147238, 21, 21, 21, 4391015343559714202, 4607583301692532010, 21, 21, 21, 13, 13, 13, 13, 4608440730319808602, 13, 4607679405567071482, 13, 21, 13, 13, 21, 21, 4607829410763966306, 13, 4607390069608605858, 4607916993929693410, 4285738000470485082, 13, 13, 13, 4609346631453477682, 4240336966545181806, 0, 4563923238798423722, 13, 5, 13, 4608014591236307074, 4608642721911060642, 4256188334730114426, 4112784823129355618, 13, 4608093932032600434, 4608520005870274970, 4607513171508918146, 4607996252527286146, 5, 13, 5, 4608871350574979274, 3844033393624094898, 5, 3289809165471127082, 13, 13, 0, 13, 13, 13, 13, 4059951089702373514, 13, 3546241665892333066, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4608040060732250618, 13] ++ suffix329
private def suffix204 : List ℕ := [0, 4608687917360899818, 4608023607089968314, 4607769490018232490, 4147821701124724410, 4050312438270110122, 4175176991126845330] ++ suffix211
private def suffix203 : List ℕ := [0] ++ suffix204
private def suffix202 : List ℕ := [0] ++ suffix203
private def suffix194 : List ℕ := [0, 3862082977620788866, 0, 13, 0, 0, 4610340736303867778, 0] ++ suffix202
private def suffix192 : List ℕ := [4212765614231204726, 3769518357812181362] ++ suffix194
private def suffix189 : List ℕ := [3362555416750846158, 4474090479348085214, 3761808946621313942] ++ suffix192
private def suffix186 : List ℕ := [3001299721701447282, 3897049682819061394, 4318956816423992042] ++ suffix189
private def suffix156 : List ℕ := [0, 4608215991400438186, 4607319606249310642, 0, 4607741696782343342, 0, 4607425807394007194, 17, 4607935349428800066, 4607337700795075106, 4607250194096216458, 17, 4607935529276508946, 4607223565981895370, 17, 4607618560954420194, 17, 4607302910574983666, 4030727526437137298, 0, 3679447468718107290, 17, 0, 13, 4410325862011903302, 4607363431390915814, 13, 0, 4012713282713971586, 4084770765133122386] ++ suffix186
private def suffix0 : List ℕ := [0, 0, 0, 7724210204674002, 13, 13, 0, 0, 6632958009268954, 1801445489786170146, 0, 0, 13, 3063322965294075158, 0, 0, 1677063274597709994, 3233590093020436658, 0, 17, 0, 13, 13, 3986393762450148218, 13, 4607934679842109850, 13, 0, 4237892693564746410, 13, 4607267053230541154, 13, 0, 6862707926862490, 4765072546200798, 6107068518509394, 0, 17, 17, 0, 826815159051496974, 1901315096759062526, 13, 447431918966312958, 0, 3053446348534787310, 1891518065722552094, 0, 2017618768980179530, 40900039593163878, 0, 17, 17, 2071663012295199322, 17, 3026426029530970322, 17, 0, 2227126778968775782, 3450289484672900502, 13, 13, 4607626755828144986, 13, 879398940649185278, 3262435723473047102, 3914292709690441062, 4104406542817611110, 0, 3751504238650788730, 17, 4607424455283789222, 17, 4309950600506518058, 17, 4607706342124678074, 4517116089068677914, 0, 17, 17, 3517764581413310462, 17, 17, 17, 4580323555360616190, 17, 698143501629657086, 17, 1, 17, 2134712616636845262, 17, 3644225872273256446, 17, 17, 17, 17, 17, 17, 3162252751608795134, 17, 17, 4382156469725007870, 4012713137179331782, 0, 4075763892153792698, 17, 4607926347344857962, 17, 5, 17, 4608313813017315602, 17, 3472281859197303130, 17, 4608066731937500454, 17, 5, 17, 4608555636143331722, 4607707402545482018, 5, 17, 17, 17, 5, 17, 4256477797573176918, 17, 17, 17, 4607618432239275302, 4336972327094045634, 17, 13, 17, 3589374746001607602, 17, 4607213399912099342, 17, 3508309970081524750, 0, 17, 3481289282866604762, 0, 0, 13, 13, 3681261692700388510, 4607363079605923310, 0, 3922641453576309690, 2966759455449352874, 1488844303671663458, 1380933834106092694, 8246926432443878] ++ suffix156

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_7.v).add T2_7.v).add v.v) T1_7 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix156 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix156 = some suffix186 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix186 = some suffix189 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix189 = some suffix192 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix192 = some suffix194 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix194 = some suffix202 := by decide +kernel

private noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_7.v).add T3_6.v).add v.v) T1_7 T2_7 T3_6 v L5

private noncomputable def run_root_6_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_6.v).add T4_0.v).add v.v) T1_7 T2_7 T3_6 T4_0 v

private theorem ok_root_6_0_0 : run_root_6_0 T5_0 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_1 : run_root_6_0 T5_1 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_2 : run_root_6_0 T5_2 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_3 : run_root_6_0 T5_3 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_4 : run_root_6_0 T5_4 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_5 : run_root_6_0 T5_5 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_6 : run_root_6_0 T5_6 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_7 : run_root_6_0 T5_7 suffix202 = some suffix202 := by decide +kernel

private theorem ok_root_6_0_8 : run_root_6_0 T5_8 suffix202 = some suffix203 := by decide +kernel

private theorem ok_root_6_0_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_6.l T4_0.l T5_9.l suffix204 = some suffix211 := by decide +kernel

private theorem ok_root_6_0_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_6.l T4_0.l T5_9.r suffix211 = some suffix329 := by decide +kernel

private theorem ok_root_6_0_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_6.l T4_0.r T5_9.l suffix329 = some suffix331 := by decide +kernel

private theorem ok_root_6_0_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_6.l T4_0.r T5_9.r suffix331 = some suffix340 := by decide +kernel

private theorem ok_root_6_0_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_6.r T4_0.l T5_9.l suffix340 = some suffix346 := by decide +kernel

private theorem ok_root_6_0_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_6.r T4_0.l T5_9.r suffix346 = some suffix549 := by decide +kernel

private theorem ok_root_6_0_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_6.r T4_0.r T5_9.l suffix549 = some suffix552 := by decide +kernel

private theorem ok_root_6_0_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_6.r T4_0.r T5_9.r suffix552 = some suffix659 := by decide +kernel

private theorem ok_root_6_0_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_6.l T4_0.l T5_9.l suffix659 = some suffix659 := by decide +kernel

private theorem ok_root_6_0_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_6.l T4_0.l T5_9.r suffix659 = some suffix660 := by decide +kernel

private theorem ok_root_6_0_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_6.l T4_0.r T5_9.l suffix660 = some suffix660 := by decide +kernel

private theorem ok_root_6_0_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_6.l T4_0.r T5_9.r suffix660 = some suffix661 := by decide +kernel

private theorem ok_root_6_0_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_6.r T4_0.l T5_9.l suffix661 = some suffix661 := by decide +kernel

private theorem ok_root_6_0_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_6.r T4_0.l T5_9.r suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_6_0_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_6.r T4_0.r T5_9.l suffix662 = some suffix662 := by decide +kernel

private theorem ok_root_6_0_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_6.r T4_0.r T5_9.r suffix662 = some suffix663 := by decide +kernel

private theorem ok_root_6_0_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_6.l T4_0.l T5_9.l suffix663 = some suffix666 := by decide +kernel

private theorem ok_root_6_0_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_6.l T4_0.l T5_9.r suffix666 = some suffix674 := by decide +kernel

private theorem ok_root_6_0_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_6.l T4_0.r T5_9.l suffix674 = some suffix674 := by decide +kernel

private theorem ok_root_6_0_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_6.l T4_0.r T5_9.r suffix674 = some suffix677 := by decide +kernel

private theorem ok_root_6_0_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_6.r T4_0.l T5_9.l suffix677 = some suffix681 := by decide +kernel

private theorem ok_root_6_0_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_6.r T4_0.l T5_9.r suffix681 = some suffix822 := by decide +kernel

private theorem ok_root_6_0_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_6.r T4_0.r T5_9.l suffix822 = some suffix825 := by decide +kernel

private theorem ok_root_6_0_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_6.r T4_0.r T5_9.r suffix825 = some suffix937 := by decide +kernel

private theorem ok_root_6_0_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_6.l T4_0.l T5_9.l suffix937 = some suffix937 := by decide +kernel

private theorem ok_root_6_0_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_6.l T4_0.l T5_9.r suffix937 = some suffix937 := by decide +kernel

private theorem ok_root_6_0_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_6.l T4_0.r T5_9.l suffix937 = some suffix937 := by decide +kernel

private theorem ok_root_6_0_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_6.l T4_0.r T5_9.r suffix937 = some suffix937 := by decide +kernel

private theorem ok_root_6_0_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_6.r T4_0.l T5_9.l suffix937 = some suffix937 := by decide +kernel

private theorem ok_root_6_0_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_6.r T4_0.l T5_9.r suffix937 = some suffix938 := by decide +kernel

private theorem ok_root_6_0_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_6.r T4_0.r T5_9.l suffix938 = some suffix938 := by decide +kernel

private theorem ok_root_6_0_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_6.r T4_0.r T5_9.r suffix938 = some suffix939 := by decide +kernel

private theorem ok_root_6_0_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_6.v).add T4_0.v).add T5_9.v) T1_7 T2_7 T3_6 T4_0 T5_9 suffix203 = some suffix939 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_7 T2_7 T3_6 T4_0 T5_9 suffix204 = some suffix939
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix663)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix659)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix340)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix329)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix211)
            · exact ok_root_6_0_9_b0
            · exact ok_root_6_0_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix331)
            · exact ok_root_6_0_9_b2
            · exact ok_root_6_0_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix346)
            · exact ok_root_6_0_9_b4
            · exact ok_root_6_0_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_6_0_9_b6
            · exact ok_root_6_0_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix661)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix660)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix659)
            · exact ok_root_6_0_9_b8
            · exact ok_root_6_0_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix660)
            · exact ok_root_6_0_9_b10
            · exact ok_root_6_0_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix662)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix661)
            · exact ok_root_6_0_9_b12
            · exact ok_root_6_0_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix662)
            · exact ok_root_6_0_9_b14
            · exact ok_root_6_0_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix677)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix674)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix666)
            · exact ok_root_6_0_9_b16
            · exact ok_root_6_0_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix674)
            · exact ok_root_6_0_9_b18
            · exact ok_root_6_0_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix822)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix681)
            · exact ok_root_6_0_9_b20
            · exact ok_root_6_0_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix825)
            · exact ok_root_6_0_9_b22
            · exact ok_root_6_0_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
            · exact ok_root_6_0_9_b24
            · exact ok_root_6_0_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
            · exact ok_root_6_0_9_b26
            · exact ok_root_6_0_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix938)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
            · exact ok_root_6_0_9_b28
            · exact ok_root_6_0_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix938)
            · exact ok_root_6_0_9_b30
            · exact ok_root_6_0_9_b31

private theorem ok_root_6_0_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_10.l.v) T1_7.l T2_7.l T3_6.l T4_0.l T5_10.l suffix940 = some suffix949 := by decide +kernel

private theorem ok_root_6_0_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_10.r.v) T1_7.l T2_7.l T3_6.l T4_0.l T5_10.r suffix949 = some suffix949 := by decide +kernel

private theorem ok_root_6_0_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_10.l.v) T1_7.l T2_7.l T3_6.l T4_0.r T5_10.l suffix949 = some suffix955 := by decide +kernel

private theorem ok_root_6_0_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_10.r.v) T1_7.l T2_7.l T3_6.l T4_0.r T5_10.r suffix955 = some suffix956 := by decide +kernel

private theorem ok_root_6_0_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_10.l.v) T1_7.l T2_7.l T3_6.r T4_0.l T5_10.l suffix956 = some suffix1015 := by decide +kernel

private theorem ok_root_6_0_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_10.r.v) T1_7.l T2_7.l T3_6.r T4_0.l T5_10.r suffix1015 = some suffix1016 := by decide +kernel

private theorem ok_root_6_0_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_10.l.v) T1_7.l T2_7.l T3_6.r T4_0.r T5_10.l suffix1016 = some suffix1092 := by decide +kernel

private theorem ok_root_6_0_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_10.r.v) T1_7.l T2_7.l T3_6.r T4_0.r T5_10.r suffix1092 = some suffix1093 := by decide +kernel

private theorem ok_root_6_0_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_10.l.v) T1_7.l T2_7.r T3_6.l T4_0.l T5_10.l suffix1093 = some suffix1094 := by decide +kernel

private theorem ok_root_6_0_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_10.r.v) T1_7.l T2_7.r T3_6.l T4_0.l T5_10.r suffix1094 = some suffix1094 := by decide +kernel

private theorem ok_root_6_0_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_10.l.v) T1_7.l T2_7.r T3_6.l T4_0.r T5_10.l suffix1094 = some suffix1095 := by decide +kernel

private theorem ok_root_6_0_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_10.r.v) T1_7.l T2_7.r T3_6.l T4_0.r T5_10.r suffix1095 = some suffix1095 := by decide +kernel

private theorem ok_root_6_0_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_10.l.v) T1_7.l T2_7.r T3_6.r T4_0.l T5_10.l suffix1095 = some suffix1096 := by decide +kernel

private theorem ok_root_6_0_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_10.r.v) T1_7.l T2_7.r T3_6.r T4_0.l T5_10.r suffix1096 = some suffix1096 := by decide +kernel

private theorem ok_root_6_0_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_10.l.v) T1_7.l T2_7.r T3_6.r T4_0.r T5_10.l suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_6_0_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_10.r.v) T1_7.l T2_7.r T3_6.r T4_0.r T5_10.r suffix1097 = some suffix1098 := by decide +kernel

private theorem ok_root_6_0_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_10.l.v) T1_7.r T2_7.l T3_6.l T4_0.l T5_10.l suffix1098 = some suffix1102 := by decide +kernel

private theorem ok_root_6_0_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.l.v).add T5_10.r.v) T1_7.r T2_7.l T3_6.l T4_0.l T5_10.r suffix1102 = some suffix1102 := by decide +kernel

private theorem ok_root_6_0_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_10.l.v) T1_7.r T2_7.l T3_6.l T4_0.r T5_10.l suffix1102 = some suffix1103 := by decide +kernel

private theorem ok_root_6_0_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.l.v).add T4_0.r.v).add T5_10.r.v) T1_7.r T2_7.l T3_6.l T4_0.r T5_10.r suffix1103 = some suffix1103 := by decide +kernel

private theorem ok_root_6_0_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_10.l.v) T1_7.r T2_7.l T3_6.r T4_0.l T5_10.l suffix1103 = some suffix1176 := by decide +kernel

private theorem ok_root_6_0_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.l.v).add T5_10.r.v) T1_7.r T2_7.l T3_6.r T4_0.l T5_10.r suffix1176 = some suffix1177 := by decide +kernel

private theorem ok_root_6_0_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_10.l.v) T1_7.r T2_7.l T3_6.r T4_0.r T5_10.l suffix1177 = some suffix1256 := by decide +kernel

private theorem ok_root_6_0_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_6.r.v).add T4_0.r.v).add T5_10.r.v) T1_7.r T2_7.l T3_6.r T4_0.r T5_10.r suffix1256 = some suffix1257 := by decide +kernel

private theorem ok_root_6_0_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_10.l.v) T1_7.r T2_7.r T3_6.l T4_0.l T5_10.l suffix1257 = some suffix1257 := by decide +kernel

private theorem ok_root_6_0_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.l.v).add T5_10.r.v) T1_7.r T2_7.r T3_6.l T4_0.l T5_10.r suffix1257 = some suffix1257 := by decide +kernel

private theorem ok_root_6_0_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_10.l.v) T1_7.r T2_7.r T3_6.l T4_0.r T5_10.l suffix1257 = some suffix1258 := by decide +kernel

private theorem ok_root_6_0_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.l.v).add T4_0.r.v).add T5_10.r.v) T1_7.r T2_7.r T3_6.l T4_0.r T5_10.r suffix1258 = some suffix1258 := by decide +kernel

private theorem ok_root_6_0_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_10.l.v) T1_7.r T2_7.r T3_6.r T4_0.l T5_10.l suffix1258 = some suffix1259 := by decide +kernel

private theorem ok_root_6_0_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.l.v).add T5_10.r.v) T1_7.r T2_7.r T3_6.r T4_0.l T5_10.r suffix1259 = some suffix1259 := by decide +kernel

private theorem ok_root_6_0_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_10.l.v) T1_7.r T2_7.r T3_6.r T4_0.r T5_10.l suffix1259 = some suffix1260 := by decide +kernel

private theorem ok_root_6_0_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_6.r.v).add T4_0.r.v).add T5_10.r.v) T1_7.r T2_7.r T3_6.r T4_0.r T5_10.r suffix1260 = some suffix1261 := by decide +kernel

private theorem ok_root_6_0_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_6.v).add T4_0.v).add T5_10.v) T1_7 T2_7 T3_6 T4_0 T5_10 suffix939 = some suffix1261 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_7 T2_7 T3_6 T4_0 T5_10 suffix940 = some suffix1261
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1098)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1093)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix956)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix949)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix949)
            · exact ok_root_6_0_10_b0
            · exact ok_root_6_0_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix955)
            · exact ok_root_6_0_10_b2
            · exact ok_root_6_0_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1016)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1015)
            · exact ok_root_6_0_10_b4
            · exact ok_root_6_0_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1092)
            · exact ok_root_6_0_10_b6
            · exact ok_root_6_0_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1095)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1094)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1094)
            · exact ok_root_6_0_10_b8
            · exact ok_root_6_0_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1095)
            · exact ok_root_6_0_10_b10
            · exact ok_root_6_0_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1096)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1096)
            · exact ok_root_6_0_10_b12
            · exact ok_root_6_0_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1097)
            · exact ok_root_6_0_10_b14
            · exact ok_root_6_0_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1257)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1103)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1102)
            · exact ok_root_6_0_10_b16
            · exact ok_root_6_0_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1103)
            · exact ok_root_6_0_10_b18
            · exact ok_root_6_0_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1177)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1176)
            · exact ok_root_6_0_10_b20
            · exact ok_root_6_0_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1256)
            · exact ok_root_6_0_10_b22
            · exact ok_root_6_0_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1258)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1257)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1257)
            · exact ok_root_6_0_10_b24
            · exact ok_root_6_0_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1258)
            · exact ok_root_6_0_10_b26
            · exact ok_root_6_0_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1259)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1259)
            · exact ok_root_6_0_10_b28
            · exact ok_root_6_0_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1260)
            · exact ok_root_6_0_10_b30
            · exact ok_root_6_0_10_b31

private theorem ok_root_6_0_11 : run_root_6_0 T5_11 suffix1261 = some suffix1262 := by decide +kernel

private theorem ok_root_6_0 : run_root_6 T4_0 suffix202 = some suffix1262 := by
  have h12 : allH [] run_root_6_0 suffix1262 = some suffix1262 := rfl
  have h11 := prepend (f := run_root_6_0) ok_root_6_0_11 h12
  have h10 := prepend (f := run_root_6_0) ok_root_6_0_10 h11
  have h9 := prepend (f := run_root_6_0) ok_root_6_0_9 h10
  have h8 := prepend (f := run_root_6_0) ok_root_6_0_8 h9
  have h7 := prepend (f := run_root_6_0) ok_root_6_0_7 h8
  have h6 := prepend (f := run_root_6_0) ok_root_6_0_6 h7
  have h5 := prepend (f := run_root_6_0) ok_root_6_0_5 h6
  have h4 := prepend (f := run_root_6_0) ok_root_6_0_4 h5
  have h3 := prepend (f := run_root_6_0) ok_root_6_0_3 h4
  have h2 := prepend (f := run_root_6_0) ok_root_6_0_2 h3
  have h1 := prepend (f := run_root_6_0) ok_root_6_0_1 h2
  have h0 := prepend (f := run_root_6_0) ok_root_6_0_0 h1
  exact h0

private theorem ok_root_6_1 : run_root_6 T4_1 suffix1262 = some suffix1276 := by decide +kernel

private theorem ok_root_6_2 : run_root_6 T4_2 suffix1276 = some suffix1276 := by decide +kernel

private theorem ok_root_6_3 : run_root_6 T4_3 suffix1276 = some suffix1276 := by decide +kernel

private theorem ok_root_6_4 : run_root_6 T4_4 suffix1276 = some suffix1276 := by decide +kernel

private theorem ok_root_6_5 : run_root_6 T4_5 suffix1276 = some suffix1277 := by decide +kernel

private theorem ok_root_6_6 : run_root_6 T4_6 suffix1277 = some suffix1279 := by decide +kernel

private theorem ok_root_6_7 : run_root_6 T4_7 suffix1279 = some suffix1280 := by decide +kernel

private theorem ok_root_6_8 : run_root_6 T4_8 suffix1280 = some suffix1280 := by decide +kernel

private theorem ok_root_6_9 : run_root_6 T4_9 suffix1280 = some suffix1280 := by decide +kernel

private theorem ok_root_6_10 : run_root_6 T4_10 suffix1280 = some suffix1280 := by decide +kernel

private theorem ok_root_6_11 : run_root_6 T4_11 suffix1280 = some suffix1293 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix202 = some suffix1293 := by
  have h12 : allH [] run_root_6 suffix1293 = some suffix1293 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

private theorem ok_root_7 : run_root T3_7 suffix1293 = some suffix1382 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix1382 = some suffix1388 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1388 = some suffix1401 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix1401 = some suffix1417 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix1417 = some suffix1428 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_7.v).add T2_7.v) T1_7 T2_7 L3 L4 L5 suffix0 = some suffix1428 := by
  have h12 : allH [] run_root suffix1428 = some suffix1428 := rfl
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
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_7 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab07_07
