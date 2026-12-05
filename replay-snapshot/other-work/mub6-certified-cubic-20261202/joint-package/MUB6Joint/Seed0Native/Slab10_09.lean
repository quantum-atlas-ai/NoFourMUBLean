import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix1177 : List ℕ := []
private def suffix1170 : List ℕ := [0, 1, 0, 0, 0, 700142623531703630, 869571708185464830] ++ suffix1177
private def suffix1131 : List ℕ := [0, 0, 1, 1, 1597029884753194590, 1498047544463543846, 1, 1, 1, 1, 1033975014582693886, 917057234202628094, 1160339462889270990, 1124389753398136510, 1, 1, 349656259926331390, 385799363137777662, 1, 0, 1151622388675374678, 269031142267940862, 1, 0, 0, 1804353642668149862, 9, 1318044116468788646, 1561133157978811566, 9, 1034273574227783094, 962268791107587630, 0, 881415043917811270, 9, 2020798622629690082, 9, 0, 1496218380142784510] ++ suffix1170
private def suffix1119 : List ℕ := [0, 0, 2038461959101345022, 9, 0, 0, 7948921278745538, 21, 7304457625689066, 7532575922432906, 2686118994565405886, 3117673412965702678] ++ suffix1131
private def suffix1078 : List ℕ := [0, 0, 0, 0, 3733489390163413722, 3679447479264738074, 4607662551684783782, 5, 3242597266605108210, 2918339433664060702, 3198904331474574910, 0, 5, 2280593015120599754, 5, 5, 3397484738397609294, 0, 0, 17, 17, 17, 17, 835763383721869310, 17, 2694527964468797438, 1532040876347903998, 0, 1677251874392120542, 1795207318569228842, 2218219969940823166, 890247358539898142, 1150630119380016814, 1462161088509385594, 413050850529779366, 1052720189960887290, 0, 1614878770307537474, 2542505420887431002, 1748702873715431978, 1244449248209869818] ++ suffix1119
private def suffix1077 : List ℕ := [0] ++ suffix1078
private def suffix1076 : List ℕ := [0] ++ suffix1077
private def suffix1075 : List ℕ := [2326658661427975142] ++ suffix1076
private def suffix1068 : List ℕ := [0, 798469741488363266, 1370250971984599330, 1524683873873565378, 42427953884694050, 853348565069117586, 1867353063296079362] ++ suffix1075
private def suffix1067 : List ℕ := [6847078237154114] ++ suffix1068
private def suffix982 : List ℕ := [0, 725114080131139922, 997032745287096290, 1657332934313286530, 1713183992569665946, 4767232778972018, 636938288653425018, 17, 1289951429452110618, 0, 21, 7419315322304042, 672099267276794306, 943912770024249314, 21, 9, 21, 21, 5478707281546242, 511708123384256850, 21, 21, 21, 21, 21, 21, 6362774793341098, 386108840141133522, 21, 9, 21, 21, 21, 21, 6521000600300090, 34964468328994914, 21, 21, 21, 21, 457445214534645498, 0, 1031921684485176422, 1587821731135887602, 17, 1966132740931721610, 187298381817716150, 1034485555049536146, 1033992677571435798, 17, 1326709838335449626, 17, 17, 7154379186765510, 818400802392513394, 17, 6214198912662450, 1219045745735243858, 1535735842814135966, 1687367123862559018, 7611776040811686, 674562768648542810, 611173419324546302, 1160845871907084938, 6468975303818558, 908473447565236626, 952524135181852214, 1489340792995584554, 7576522563697982, 422493216583981898, 269014303909092990, 980807508429904722, 1151113879967766818, 21, 21, 7365970398477510, 656297981959477986, 6372029143886346, 115356360237734114, 639735445341908934, 809025051465865890, 21, 21, 7401137104534814, 224124173130144806] ++ suffix1067
private def suffix921 : List ℕ := [0, 1585273798451235162, 17, 1031331396245523130, 17, 1414136033359616434, 0, 21, 21, 17, 1333071334983375514, 21, 21, 21, 17, 17, 21, 21, 21, 1522230460384541314, 626252381179796066, 21, 21, 21, 21, 21, 21, 4606098744884342, 21, 21, 2143719284079205154, 0, 17, 17, 17, 17, 68778476439023614, 17, 17, 17, 17, 1900524273156021098, 535935647804649194, 17, 1576266392701570822, 140249742984830974, 6484656771477070, 798180449328754686, 267904867418144766, 17, 671042472497970822, 17, 17, 21, 21, 339971274242797566, 21, 6450202111700438, 5302466684951322, 193662538928926598, 21] ++ suffix982
private def suffix912 : List ℕ := [0, 203452583629883154, 231570342719460762, 21, 6574967065020298, 21, 21, 21, 21] ++ suffix921
private def suffix906 : List ℕ := [0, 21, 21, 21, 21, 21] ++ suffix912
private def suffix865 : List ℕ := [0, 1585556175965480810, 2269822157603903906, 9, 2396925624741779090, 0, 9, 1235220684382332922, 9, 9, 9, 429894172986525066, 9, 645865065866856146, 872303914303624586, 9, 9, 916662843561333938, 0, 9, 2388432893052459274, 1640250458469816746, 1830945656580085738, 17, 5, 1497028365893277370, 1768238412554311250, 2046748813997119594, 5, 9, 1200977767785568898, 861924233209460922, 1507144060492584762, 1758509718847887850, 1876403873355143234, 97727869685341122, 926641142533986682, 926328576297409450, 5, 1695855594835023746, 250551494577757178] ++ suffix906
private def suffix802 : List ℕ := [0, 2053647919355693114, 17, 2567057078790502202, 2126057039706449410, 3107489136750938298, 0, 9, 17, 2882371411544721506, 9, 2440956504106182762, 2171524542753244946, 2720179908434504098, 2513692973633009794, 1113665928720313726, 2053646875721496674, 0, 2197761969408465130, 9, 21, 9, 2044639513174014378, 1630440946441922890, 1585659139218790298, 9, 1918538509295679618, 1568059269476558650, 9, 21, 21, 1738394446648400266, 1189519174338029714, 9, 21, 21, 2657129332676225490, 0, 17, 2296894930181589298, 17, 17, 17, 17, 17, 17, 2269819537600960890, 1901018010573842570, 2549042916117596850, 2270084911095315098, 762081147116555518, 195724034792414326, 798101233941073806, 484227484594740758, 2098682665610115698, 1054332969865804874, 2377906039789890482, 1936554432222620910, 374507352775110350, 6493496291962286, 780077970124623870, 132840962732154878, 6230008596180486] ++ suffix865
private def suffix800 : List ℕ := [0, 420341873663067194] ++ suffix802
private def suffix796 : List ℕ := [0, 9, 21, 21] ++ suffix800
private def suffix795 : List ℕ := [1261016304410126890] ++ suffix796
private def suffix794 : List ℕ := [1855490419868338586] ++ suffix795
private def suffix793 : List ℕ := [121605899988027458] ++ suffix794
private def suffix792 : List ℕ := [887216723876063354] ++ suffix793
private def suffix791 : List ℕ := [9] ++ suffix792
private def suffix790 : List ℕ := [0] ++ suffix791
private def suffix788 : List ℕ := [0, 1262059702035259390] ++ suffix790
private def suffix781 : List ℕ := [6368804975467322, 0, 5628889143838362, 0, 1750101453022507206, 0, 0] ++ suffix788
private def suffix780 : List ℕ := [0] ++ suffix781
private def suffix779 : List ℕ := [0] ++ suffix780
private def suffix637 : List ℕ := [0, 17, 17, 4409029496584939802, 0, 17, 17, 4607416329247943122, 4075762720852240714, 4607547806937639714, 17, 17, 4608304502320155410, 0, 17, 17, 17, 4138814347845969938, 4291937946373342730, 21, 0, 17, 17, 17, 17, 17, 17, 17, 17, 4012713232181069738, 4057749743917606578, 21, 21, 3940655432169105554, 0, 17, 21, 21, 17, 17, 17, 21, 17, 17, 3985692081336575426, 21, 21, 5, 3805548079417911034, 4273923574911931666, 4309951581162334274, 17, 4183850954474472738, 21, 21, 3652425468518655986, 4039736067510920842, 4093778498070006130, 4256454752386160690, 4607364029665217194, 4607488265963641370, 17, 3841577081752709002, 4400022953881111018, 21, 3643418011088071010, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 17, 3832570260965844962, 17, 4571187790846368274, 17, 17, 17, 17, 17, 17, 17, 17, 4345979517951601602, 4445059886498135010, 0, 17, 21, 4336974205607654970, 4057750697106253370, 3796542584731113506, 13, 3689665612616833626, 4607875267305340014, 3298388877709941450, 3742498035308554514, 0, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4057750747185647046, 17, 0, 17, 13, 3296643643695938210, 13, 3415008122547215454, 2585813850726141038, 13, 0, 2848337199940769474, 2271920874292590730, 2622981469185774858] ++ suffix779
private def suffix636 : List ℕ := [744202244946806722] ++ suffix637
private def suffix635 : List ℕ := [1857448972592607790] ++ suffix636
private def suffix627 : List ℕ := [0, 2009616984283660766, 1396854756119749614, 1909851696864786202, 1983399764805959686, 2550730636214702582, 1068844049007157646, 1758009140376966450] ++ suffix635
private def suffix537 : List ℕ := [0, 17, 17, 2314857547777361538, 13, 17, 13, 13, 1891519483162888146, 13, 17, 13, 2954368694516519694, 13, 3368699954152916346, 13, 0, 3125504819221312182, 13, 17, 13, 1972618697402037182, 1631758706831245486, 2549044427971110322, 13, 13, 13, 13, 13, 1585274022066992418, 13, 17, 13, 3116559390253740038, 13, 3449764335632740910, 13, 1513770719647232390, 1335330294145220614, 896647333660632326, 13, 13, 13, 13, 13, 761370746541830710, 13, 1657332337122358522, 13, 13, 0, 17, 13, 17, 13, 17, 13, 17, 13, 13, 13, 17, 13, 17, 13, 17, 13, 3724484092913001422, 13, 13, 13, 2715, 13, 3404729777751291818, 13, 13, 13, 13, 13, 1540547729692932458, 13, 17, 13, 13, 13, 13, 743102638889870970, 13, 1828593387777796602, 13] ++ suffix627
private def suffix449 : List ℕ := [0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2972382336969356674, 17, 17, 2531029015326021546, 0, 17, 17, 17, 17, 17, 2287834472721815170, 17, 17, 17, 17, 17, 17, 17, 2071661733348120418, 17, 17, 2972381323500443066, 3017417740777354206, 17, 3233590685818483994, 2306041891080107810, 2044771974177092962, 2603086046748800986, 653029856290924610, 2810330987467109970, 2819329794389308602, 17, 3089475549047477714, 21, 1810760826714322578, 2431949307968919698, 486396969765804514, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2715, 17, 17, 17, 17, 17, 17, 17, 1351087968872033314, 17, 17, 2693159425982994026, 17, 2116698158552086714, 1675346073682884642, 2359893319475931642] ++ suffix537
private def suffix435 : List ℕ := [0, 2621102047670448942, 1049979380563178094, 1657332080103605282, 1433032966637609318, 13, 21, 1040339295991256458, 13, 2432118255494205446, 941699831942304094, 1042086170858700806, 5145146970157942, 13] ++ suffix449
private def suffix418 : List ℕ := [0, 2278827943641453358, 17, 2684151901053031738, 21, 2278827539587036946, 2026626398716999202, 17, 21, 1594281109208004378, 5, 2576065527285519206, 21, 1972582558952486466, 1504208825064805474, 2170741869753783362, 797302442336187890] ++ suffix435
private def suffix417 : List ℕ := [2981390446496605458] ++ suffix418
private def suffix416 : List ℕ := [3373204277613319786] ++ suffix417
private def suffix415 : List ℕ := [2260814661688881422] ++ suffix416
private def suffix414 : List ℕ := [2513015501709694090] ++ suffix415
private def suffix332 : List ℕ := [0, 3431749740036441006, 17, 3089476366285120562, 3413735642190530066, 3179548229447115914, 17, 2711174109053953370, 2648503411415175742, 17, 3197766841233765650, 3643419051615355062, 3913635106121843526, 3062613244585066806, 3643419455391384518, 3305649216708076014, 3625404875667842138, 13, 0, 3508310916832665782, 3670440580383122054, 13, 9, 3062507725828121350, 9, 3314656029567005126, 13, 17, 13, 2315182548741481214, 2091195919739535454, 2819260440291599442, 2658271670158430582, 3297231166824726534, 3823598375541702662, 13, 2315851275149254806, 9, 2828795757566419230, 2559983946046238726, 3224927230609379334, 13, 3643419119915651350, 13, 1991398519213015318, 1830637948695371782, 2567252727644488110, 2253774535978061982, 2262139586376548358, 0, 17, 13, 17, 3422743116675286154, 3243801047952528110, 17, 5, 17, 13, 17, 13, 17, 3072594039212626910, 17, 17, 4039736127583019446, 13, 4273923548442952430, 13, 3472300850575385006, 2920210523595313630, 4003708563762787190, 3019438990697698418, 3868599264144343750, 13, 4138815499156964350, 13, 2013148615686436286, 2659080909688673062, 3706470876125541762, 13, 2793608356508873662] ++ suffix414
private def suffix143 : List ℕ := [0, 17, 17, 17, 17, 17, 3071461288793884154, 17, 17, 17, 17, 17, 17, 17, 2801245396925253306, 17, 17, 3449763236351735178, 3472281612588209134, 3670439660786427554, 3706468870214321530, 3188554234860901906, 3107489965805671530, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3544338665187849682, 17, 17, 3215575347084367746, 3269618873434093234, 17, 3413734181634557770, 17, 17, 17, 17, 17, 3170539539780753242, 17, 17, 0, 17, 17, 17, 17, 9, 17, 17, 17, 17, 17, 17, 17, 3341677403983693242, 17, 17, 3679447023463969962, 3922641953281925830, 3805547941749089602, 4075764503644767134, 3368698537875187050, 3580368519652582166, 3553346294244697642, 3850584763372487714, 3580367685519840602, 3787533783904617398, 3706468603792385522, 3949663533518029954, 3233590359916353106, 3386713460546421866, 3422741707298170642, 3652426096023897466, 3251604938500068890, 3224583727379289274, 17, 3490296182355060282, 2891316770972718810, 0, 17, 3296641021021393870, 17, 17, 2729186862558729818, 9, 17, 2972381916771042754, 17, 3152525772673512578, 17, 17, 2585071622817560322, 2495000081543443866, 17, 2801245044847244962, 3233590136511714426, 3350684190897762854, 3359691080491103570, 3508310332180575118, 2657129088283497850, 2540115268843737838, 2900323678320916066, 2909331487812924514, 3107489303869945122, 3188554535408554774, 3251604646358808050, 3377705882685469786, 2486071449882719834, 2296841586505331722, 2756208434251249442, 1009042509665982010, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3062453071301335026, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3481288407692645890, 3661432873907373194, 17, 3823562632089757010, 3098482242087024418, 2715, 2715, 3472281921674004138, 17, 3535332024027059538, 17, 17, 2972381392227678178, 2715, 17, 2715] ++ suffix332
private def suffix136 : List ℕ := [0, 2936353867168813622, 2197781361462199014, 2423708847520481286, 2819691388477902854, 1829084403653013686, 1839222677796020230] ++ suffix143
private def suffix115 : List ℕ := [0, 3179547318981743962, 3161533229869233134, 2873302398509848026, 9, 2711172975183926370, 2621101326460433006, 17, 2927346135036318874, 1828590929091187558, 2594079333206578802, 2413935769228137802, 3242597550732604422, 3242597954711187878, 2828266119053882498, 2639185862121280046, 2990396074553324714, 2927346092288357006, 1540861870112436710, 2440956679840109914, 2125705281785312054] ++ suffix136
private def suffix114 : List ℕ := [3458771732627292990] ++ suffix115
private def suffix113 : List ℕ := [4499103661417370294] ++ suffix114
private def suffix112 : List ℕ := [2765525348294733830] ++ suffix113
private def suffix111 : List ℕ := [2918339159145067430] ++ suffix112
private def suffix110 : List ℕ := [2170742599938336882] ++ suffix111
private def suffix109 : List ℕ := [17] ++ suffix110
private def suffix108 : List ℕ := [1513217265337099882] ++ suffix109
private def suffix107 : List ℕ := [1954569345609566010] ++ suffix108
private def suffix106 : List ℕ := [17] ++ suffix107
private def suffix105 : List ℕ := [2287835915662148954] ++ suffix106
private def suffix104 : List ℕ := [17] ++ suffix105
private def suffix103 : List ℕ := [2495001695870830490] ++ suffix104
private def suffix102 : List ℕ := [2819260104332331010] ++ suffix103
private def suffix101 : List ℕ := [1909533873598432634] ++ suffix102
private def suffix100 : List ℕ := [2305849884591146658] ++ suffix101
private def suffix99 : List ℕ := [17] ++ suffix100
private def suffix98 : List ℕ := [17] ++ suffix99
private def suffix97 : List ℕ := [2576066205990020178] ++ suffix98
private def suffix96 : List ℕ := [2774224039553467922] ++ suffix97
private def suffix95 : List ℕ := [0] ++ suffix96
private def suffix69 : List ℕ := [0, 17, 17, 2729187708280751930, 17, 17, 3143518676480808386, 3661432401301415818, 2783230448836638242, 0, 17, 17, 17, 17, 17, 17, 3490295323693373066, 17, 3323661824141129482, 3625402981730572298, 17, 17, 3053445958042302370, 17, 2053647884602431226, 1616969829971918682] ++ suffix95
private def suffix54 : List ℕ := [0, 2576065493034292530, 0, 2260813931645039510, 1414137476787057802, 986533853083472510, 1954569346012656666, 923245418210637074, 608389899957879750, 1094812723100643774, 302267579110298366, 77536821255762286, 916029430611009542, 952331000826544174, 0] ++ suffix69
private def suffix48 : List ℕ := [0, 2279506024328425478, 0, 0, 4607949663183317762, 0] ++ suffix54
private def suffix31 : List ℕ := [0, 0, 17, 0, 878207917910260750, 4606759716633766, 761114928952310746, 0, 4677661262773106, 0, 17, 0, 653029036362951362, 5312616828454202, 1657332130690501066, 716080723980798154, 635015766729034434] ++ suffix48
private def suffix5 : List ℕ := [0, 942153929238060806, 0, 338047486356618998, 0, 950606974842265502, 1, 0, 365288557050167262, 815156728700821078, 4552905474276998, 734092524019719358, 5423778384707238, 4781775615581990, 4535643782414070, 5389379957890238, 761114465154571582, 4659416250211670, 0, 5477873614662530, 0, 0, 671043013999225834, 0, 9, 9] ++ suffix31
private def suffix0 : List ℕ := [1032582163502390830, 123092533369601550, 896344126222499350, 0, 0] ++ suffix5

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_9.v).add v.v) T1_10 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix31 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix31 = some suffix48 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix48 = some suffix48 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix48 = some suffix48 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix48 = some suffix48 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix48 = some suffix54 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_9.v).add T3_7.v).add v.v) T1_10 T2_9 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix54 = some suffix69 := by decide +kernel

private noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_9.v).add T3_7.v).add T4_8.v).add v.v) T1_10 T2_9 T3_7 T4_8 v

private theorem ok_root_7_8_0 : run_root_7_8 T5_0 suffix69 = some suffix69 := by decide +kernel

private theorem ok_root_7_8_1 : run_root_7_8 T5_1 suffix69 = some suffix95 := by decide +kernel

private theorem ok_root_7_8_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.l T4_8.l T5_2.l suffix96 = some suffix97 := by decide +kernel

private theorem ok_root_7_8_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.l T4_8.l T5_2.r suffix97 = some suffix98 := by decide +kernel

private theorem ok_root_7_8_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.l T4_8.r T5_2.l suffix98 = some suffix99 := by decide +kernel

private theorem ok_root_7_8_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.l T4_8.r T5_2.r suffix99 = some suffix100 := by decide +kernel

private theorem ok_root_7_8_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.r T4_8.l T5_2.l suffix100 = some suffix101 := by decide +kernel

private theorem ok_root_7_8_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.r T4_8.l T5_2.r suffix101 = some suffix102 := by decide +kernel

private theorem ok_root_7_8_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.r T4_8.r T5_2.l suffix102 = some suffix103 := by decide +kernel

private theorem ok_root_7_8_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.r T4_8.r T5_2.r suffix103 = some suffix104 := by decide +kernel

private theorem ok_root_7_8_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.l T4_8.l T5_2.l suffix104 = some suffix105 := by decide +kernel

private theorem ok_root_7_8_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.l T4_8.l T5_2.r suffix105 = some suffix106 := by decide +kernel

private theorem ok_root_7_8_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.l T4_8.r T5_2.l suffix106 = some suffix107 := by decide +kernel

private theorem ok_root_7_8_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.l T4_8.r T5_2.r suffix107 = some suffix107 := by decide +kernel

private theorem ok_root_7_8_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.r T4_8.l T5_2.l suffix107 = some suffix108 := by decide +kernel

private theorem ok_root_7_8_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.r T4_8.l T5_2.r suffix108 = some suffix109 := by decide +kernel

private theorem ok_root_7_8_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.r T4_8.r T5_2.l suffix109 = some suffix110 := by decide +kernel

private theorem ok_root_7_8_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.r T4_8.r T5_2.r suffix110 = some suffix111 := by decide +kernel

private theorem ok_root_7_8_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.l T4_8.l T5_2.l suffix111 = some suffix112 := by decide +kernel

private theorem ok_root_7_8_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.l T4_8.l T5_2.r suffix112 = some suffix113 := by decide +kernel

private theorem ok_root_7_8_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.l T4_8.r T5_2.l suffix113 = some suffix114 := by decide +kernel

private theorem ok_root_7_8_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.l T4_8.r T5_2.r suffix114 = some suffix115 := by decide +kernel

private theorem ok_root_7_8_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.r T4_8.l T5_2.l suffix115 = some suffix136 := by decide +kernel

private theorem ok_root_7_8_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.r T4_8.l T5_2.r suffix136 = some suffix143 := by decide +kernel

private theorem ok_root_7_8_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.r T4_8.r T5_2.l suffix143 = some suffix332 := by decide +kernel

private theorem ok_root_7_8_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.r T4_8.r T5_2.r suffix332 = some suffix414 := by decide +kernel

private theorem ok_root_7_8_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.l T4_8.l T5_2.l suffix414 = some suffix415 := by decide +kernel

private theorem ok_root_7_8_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.l T4_8.l T5_2.r suffix415 = some suffix416 := by decide +kernel

private theorem ok_root_7_8_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.l T4_8.r T5_2.l suffix416 = some suffix417 := by decide +kernel

private theorem ok_root_7_8_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.l T4_8.r T5_2.r suffix417 = some suffix418 := by decide +kernel

private theorem ok_root_7_8_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.r T4_8.l T5_2.l suffix418 = some suffix435 := by decide +kernel

private theorem ok_root_7_8_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.r T4_8.l T5_2.r suffix435 = some suffix449 := by decide +kernel

private theorem ok_root_7_8_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.r T4_8.r T5_2.l suffix449 = some suffix537 := by decide +kernel

private theorem ok_root_7_8_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.r T4_8.r T5_2.r suffix537 = some suffix627 := by decide +kernel

private theorem ok_root_7_8_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_2.v) T1_10 T2_9 T3_7 T4_8 T5_2 suffix95 = some suffix627 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_9 T3_7 T4_8 T5_2 suffix96 = some suffix627
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix104)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix100)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix98)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix97)
            · exact ok_root_7_8_2_b0
            · exact ok_root_7_8_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix99)
            · exact ok_root_7_8_2_b2
            · exact ok_root_7_8_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix102)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix101)
            · exact ok_root_7_8_2_b4
            · exact ok_root_7_8_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix103)
            · exact ok_root_7_8_2_b6
            · exact ok_root_7_8_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix107)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix106)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix105)
            · exact ok_root_7_8_2_b8
            · exact ok_root_7_8_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix107)
            · exact ok_root_7_8_2_b10
            · exact ok_root_7_8_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix109)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix108)
            · exact ok_root_7_8_2_b12
            · exact ok_root_7_8_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix110)
            · exact ok_root_7_8_2_b14
            · exact ok_root_7_8_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix414)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix115)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix113)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix112)
            · exact ok_root_7_8_2_b16
            · exact ok_root_7_8_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
            · exact ok_root_7_8_2_b18
            · exact ok_root_7_8_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix143)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
            · exact ok_root_7_8_2_b20
            · exact ok_root_7_8_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix332)
            · exact ok_root_7_8_2_b22
            · exact ok_root_7_8_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix418)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix416)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix415)
            · exact ok_root_7_8_2_b24
            · exact ok_root_7_8_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix417)
            · exact ok_root_7_8_2_b26
            · exact ok_root_7_8_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix449)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
            · exact ok_root_7_8_2_b28
            · exact ok_root_7_8_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
            · exact ok_root_7_8_2_b30
            · exact ok_root_7_8_2_b31

private theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix627 = some suffix635 := by decide +kernel

private theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix636 = some suffix637 := by decide +kernel

private theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix637 = some suffix637 := by decide +kernel

private theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix637 = some suffix637 := by decide +kernel

private theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix637 = some suffix637 := by decide +kernel

private theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix637 = some suffix637 := by decide +kernel

private theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix637 = some suffix637 := by decide +kernel

private theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix637 = some suffix637 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix69 = some suffix637 := by
  have h12 : allH [] run_root_7_8 suffix637 = some suffix637 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

private theorem ok_root_7_9 : run_root_7 T4_9 suffix637 = some suffix779 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix779 = some suffix780 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix54 = some suffix780 := by
  have h12 : allH [] run_root_7 suffix780 = some suffix780 := rfl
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

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_9.v).add T3_8.v).add v.v) T1_10 T2_9 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix780 = some suffix780 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix780 = some suffix781 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix781 = some suffix788 := by decide +kernel

private noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_9.v).add T3_8.v).add T4_8.v).add v.v) T1_10 T2_9 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix788 = some suffix788 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix788 = some suffix790 := by decide +kernel

private theorem ok_root_8_8_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.l T4_8.l T5_2.l suffix791 = some suffix791 := by decide +kernel

private theorem ok_root_8_8_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.l T4_8.l T5_2.r suffix791 = some suffix792 := by decide +kernel

private theorem ok_root_8_8_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.l T4_8.r T5_2.l suffix792 = some suffix792 := by decide +kernel

private theorem ok_root_8_8_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.l T4_8.r T5_2.r suffix792 = some suffix792 := by decide +kernel

private theorem ok_root_8_8_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.r T4_8.l T5_2.l suffix792 = some suffix792 := by decide +kernel

private theorem ok_root_8_8_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.r T4_8.l T5_2.r suffix792 = some suffix792 := by decide +kernel

private theorem ok_root_8_8_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.r T4_8.r T5_2.l suffix792 = some suffix792 := by decide +kernel

private theorem ok_root_8_8_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.r T4_8.r T5_2.r suffix792 = some suffix792 := by decide +kernel

private theorem ok_root_8_8_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.l T4_8.l T5_2.l suffix792 = some suffix793 := by decide +kernel

private theorem ok_root_8_8_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.l T4_8.l T5_2.r suffix793 = some suffix794 := by decide +kernel

private theorem ok_root_8_8_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.l T4_8.r T5_2.l suffix794 = some suffix795 := by decide +kernel

private theorem ok_root_8_8_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.l T4_8.r T5_2.r suffix795 = some suffix796 := by decide +kernel

private theorem ok_root_8_8_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.r T4_8.l T5_2.l suffix796 = some suffix796 := by decide +kernel

private theorem ok_root_8_8_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.r T4_8.l T5_2.r suffix796 = some suffix796 := by decide +kernel

private theorem ok_root_8_8_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.r T4_8.r T5_2.l suffix796 = some suffix796 := by decide +kernel

private theorem ok_root_8_8_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.r T4_8.r T5_2.r suffix796 = some suffix796 := by decide +kernel

private theorem ok_root_8_8_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_8.l T4_8.l T5_2.l suffix796 = some suffix800 := by decide +kernel

private theorem ok_root_8_8_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_8.l T4_8.l T5_2.r suffix800 = some suffix802 := by decide +kernel

private theorem ok_root_8_8_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_8.l T4_8.r T5_2.l suffix802 = some suffix865 := by decide +kernel

private theorem ok_root_8_8_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_8.l T4_8.r T5_2.r suffix865 = some suffix906 := by decide +kernel

private theorem ok_root_8_8_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_8.r T4_8.l T5_2.l suffix906 = some suffix906 := by decide +kernel

private theorem ok_root_8_8_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_8.r T4_8.l T5_2.r suffix906 = some suffix906 := by decide +kernel

private theorem ok_root_8_8_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_8.r T4_8.r T5_2.l suffix906 = some suffix906 := by decide +kernel

private theorem ok_root_8_8_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_8.r T4_8.r T5_2.r suffix906 = some suffix906 := by decide +kernel

private theorem ok_root_8_8_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_8.l T4_8.l T5_2.l suffix906 = some suffix912 := by decide +kernel

private theorem ok_root_8_8_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_8.l T4_8.l T5_2.r suffix912 = some suffix921 := by decide +kernel

private theorem ok_root_8_8_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_8.l T4_8.r T5_2.l suffix921 = some suffix982 := by decide +kernel

private theorem ok_root_8_8_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_8.l T4_8.r T5_2.r suffix982 = some suffix1067 := by decide +kernel

private theorem ok_root_8_8_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_8.r T4_8.l T5_2.l suffix1067 = some suffix1067 := by decide +kernel

private theorem ok_root_8_8_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_8.r T4_8.l T5_2.r suffix1067 = some suffix1067 := by decide +kernel

private theorem ok_root_8_8_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_8.r T4_8.r T5_2.l suffix1067 = some suffix1067 := by decide +kernel

private theorem ok_root_8_8_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_8.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_8.r T4_8.r T5_2.r suffix1067 = some suffix1068 := by decide +kernel

private theorem ok_root_8_8_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_9.v).add T3_8.v).add T4_8.v).add T5_2.v) T1_10 T2_9 T3_8 T4_8 T5_2 suffix790 = some suffix1068 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_9 T3_8 T4_8 T5_2 suffix791 = some suffix1068
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix791)
            · exact ok_root_8_8_2_b0
            · exact ok_root_8_8_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
            · exact ok_root_8_8_2_b2
            · exact ok_root_8_8_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
            · exact ok_root_8_8_2_b4
            · exact ok_root_8_8_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
            · exact ok_root_8_8_2_b6
            · exact ok_root_8_8_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix794)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix793)
            · exact ok_root_8_8_2_b8
            · exact ok_root_8_8_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix795)
            · exact ok_root_8_8_2_b10
            · exact ok_root_8_8_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
            · exact ok_root_8_8_2_b12
            · exact ok_root_8_8_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
            · exact ok_root_8_8_2_b14
            · exact ok_root_8_8_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix802)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix800)
            · exact ok_root_8_8_2_b16
            · exact ok_root_8_8_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix865)
            · exact ok_root_8_8_2_b18
            · exact ok_root_8_8_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
            · exact ok_root_8_8_2_b20
            · exact ok_root_8_8_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
            · exact ok_root_8_8_2_b22
            · exact ok_root_8_8_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1067)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix921)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix912)
            · exact ok_root_8_8_2_b24
            · exact ok_root_8_8_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix982)
            · exact ok_root_8_8_2_b26
            · exact ok_root_8_8_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1067)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1067)
            · exact ok_root_8_8_2_b28
            · exact ok_root_8_8_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1067)
            · exact ok_root_8_8_2_b30
            · exact ok_root_8_8_2_b31

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix1068 = some suffix1075 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix1075 = some suffix1076 := by decide +kernel

private theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix1077 = some suffix1078 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix1078 = some suffix1078 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix788 = some suffix1078 := by
  have h12 : allH [] run_root_8_8 suffix1078 = some suffix1078 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

private theorem ok_root_8_9 : run_root_8 T4_9 suffix1078 = some suffix1119 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1119 = some suffix1119 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1119 = some suffix1119 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix780 = some suffix1119 := by
  have h12 : allH [] run_root_8 suffix1119 = some suffix1119 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

private theorem ok_root_9 : run_root T3_9 suffix1119 = some suffix1131 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix1131 = some suffix1170 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix1170 = some suffix1177 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_10.v).add T2_9.v) T1_10 T2_9 L3 L4 L5 suffix0 = some suffix1177 := by
  have h12 : allH [] run_root suffix1177 = some suffix1177 := rfl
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
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_10 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab10_09
