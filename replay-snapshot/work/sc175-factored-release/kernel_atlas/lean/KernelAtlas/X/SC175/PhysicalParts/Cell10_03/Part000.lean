import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_3.v).add v.v) T1_10 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 7673141663033634, 0, 8083279908588466, 7986497174637178, 8391358247746194, 8329751304489138, 21, 7897995816323986, 7840838450604602, 0, 278449116840606894, 314222827254680402, 440772218084154274, 449577107262912954, 1124769605295479514, 7906954581281990, 7717915916209106, 8118146964290750, 170432828972998294, 7942311045573442, 80000462883421478, 0, 1292529620349234050, 8713421690833482, 21, 0, 8259339661469426, 0, 494384405185742810, 1245865418041960730, 13, 7744433379879386, 277547518157663042, 0, 1364586415942659246, 8598694977284826, 21, 573843912090617130, 1392812948801742878, 2929287031545481074, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_1.v).add v.v) T1_10 T2_3 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix43 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix45 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([8467546968889810, 0, 0, 206347542187068354, 251207616843942410, 332712215114172834, 8320886526076618, 422643470391813946, 990387293571310954, 7849693926689870, 7726660411198226, 8091518025141146, 40530491285620522, 99077576959536406, 860185051545052742, 0, 9, 1079557506077575810, 936150583986764538, 1724442975806322170, 1741525052879718882, 1894866887270000562, 8127165024857614, 7823906150485134, 1173701789046680670, 1309064349169716090, 0, 259972924575120526, 7454531315768870, 7735723495668706, 7700744996568366, 7924658712951966, 7907340737715958, 890920472262098542, 0, 61568250333215750, 367619510620765398, 97500290345921370, 412532361634319398, 295737838196092006, 9, 376661894118050658, 754682787370781822, 52851322550581914, 331880985090644890, 106797761072814522, 394799438503926466, 224106855176944226, 593151335429159914, 350036121021933866, 701026620413184666, 21, 7340268039527814, 21, 7225978968362230, 7454428119592222, 124381149728452342, 7348986722962518, 250288425416330678, 7665440667761458, 7595303574781046, 7595132070091394, 7489827776527290, 7806126272748426, 7718482565946782, 7691931724409474, 8574975404120678, 0, 799525269874535702, 9, 673890673611037886, 736765146584390642, 1132686089216990494, 1061138667936898470, 1132958767706770502, 9, 322328427494203030, 403217298972798430, 727467589140500478, 772283769155964670, 241553905660968398, 673530033574805222, 331441180297141478, 763373327766855174, 457682706299166622, 1299292559860985854, 1173841908060159114, 1226927428968181654, 1516849210478111806, 9, 0, 494947354002418298, 9, 764661954887944226, 1498145783250020930, 9, 16409107462049302, 1087755078227430902, 8408202267299086, 1061550920113606182, 540429653793658610, 0, 927, 927, 819, 819, 927, 927, 927, 927, 927, 927, 927, 927, 819, 819, 927, 927, 819, 927, 927, 2372272701452810514, 2875866756599044706, 0, 9, 1966061609493237174, 1893775694993960206, 9, 0, 1993066512719072350] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix175 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([1589168142300260954, 8854429116606890, 0, 0, 503620302867957010, 1125169827487761150, 7827004308321674, 8408632176125434, 0, 1034336972289681738, 0, 13, 9, 566085758118643642, 818032250268518626, 13, 917340140439226026, 1191760650135078946, 1254696695801480978, 1804162237583976474, 1282087729167058050, 1956862412768708170, 1777729917788955914, 2389506416640853898, 1831500495024841502, 2389225474240357770, 7542585927158586, 0, 124442723298323122, 457454008724122498, 439606735856470658, 817601240876280722, 151737000331913442, 448719488755493354, 493658728031365394, 457972978564818954, 799929890460019058, 547939418046539522, 880862742449875034, 43131639300336718, 349209287653354670, 21, 25381123950390010, 70311567133248034, 7586507490920834, 0, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 7498658263615610, 6754743506347598, 0, 844402936516021366, 9, 799648415633984290, 1200020181352615014, 853550873699494490, 13, 1218307258452527906, 1713131470854974686, 1290206522950519306, 1775979555675057106, 466100568022355254, 862153451723476462, 403322852500073494, 853216621937929542, 466223713735707466, 934070309031898246, 0, 927, 906925565742878366, 927, 906899177472265838, 927, 9, 927, 927, 826080675064999350, 927, 835043893863091582, 927, 927, 927, 927, 927, 771861557487496886, 927, 780833572378611326, 927, 1086761644137607166, 927, 927, 927, 690990278513786334, 927, 927, 927, 927, 927, 927, 1343739544521510462, 357226926026115166, 1442581241980103950, 168475423879984334, 901691890548131642, 0, 944502475092518522, 1443927043893954730, 1524789527399614226, 970485901062933830, 296496745938941346, 0, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 349842606691256066, 0, 927, 927, 2893679240106170618, 0, 9, 2127629418651617642, 9, 1848467376319024174, 2442484765222677662, 1812183861969808154, 2451201938220985358, 9, 3163174255948151162, 0, 0, 0, 2514939038144678266, 2676374025598846994, 2127277755318963074, 2333612270974159306, 2713026215486695962] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix351 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([0, 2802109777456236210, 3269718878391724202] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix354 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([2551126139069056450, 2749336689346045802, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix357 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 2750293895822698650, 0, 0, 2767693529893226370, 9, 2633165533455890282, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix365 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([0, 2300421858550593634, 0, 1922296064547116546] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix369 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([179877371560589098, 8433316272313954] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix371 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([486385054452660682] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix372 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix372 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix372 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix43 = some suffix372 := by
  have h12 : allH [] run_root_1 suffix372 = some suffix372 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix372 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 2345791346149190814, 0, 0, 0, 2426671803741255858, 0, 2876438296487033138, 2391099145494268982, 1769858333657713482, 1319551925170026514, 0, 0, 2813300447579944746, 9, 3689400718570420410, 0, 0, 0, 3254441580843669618, 3272833768971728834, 3254854297136289954, 3763760247919564610, 3547578669838465026, 9, 0, 0, 3272254012811040714, 3245715856565925482, 3209635141981983938, 0, 3147282108154378010, 3165243334968711370, 3444101431952897786, 3254862286782052338, 3237056395043198114, 0, 0, 3012271512011789434, 963766954520765750, 0, 945752848114980050, 1886273775783451042, 1193387936548288810, 2201099139673917930, 2183229876841638386] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_3.v).add v.v) T1_10 T2_3 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix418 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0, 2345379850744765702, 1463369862549200638, 2057342464997465590, 477300944523468798, 0, 684053741817867582, 8205415781100654, 8706981761520914] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix428 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 0, 2084197176050248918, 2255254582305049654, 0, 2255720586256002502, 5, 2490215758983184070, 3075797432802484118, 2490048495777226310, 2877665600568770358, 2219788348691820070, 2409282632207974262, 3075841018290061310, 2436136958176280310, 2895811545386942438, 0, 1949326613021060470, 2012332941439946022, 9, 2003510666296618398, 1643011821803154678, 2066464175207787846, 1751036511360019630, 2012271420328406302, 2400038290629148238, 2021454721831808358, 2399932617254125030, 2066420237692390678, 1850317686883937710, 1931338405222346086, 1715007525362633974, 1841468894612688406, 1417893344366415182, 1940451191952870846, 1579961229451693318, 2165666099995389430, 1940284091955481950, 2310071610679885542, 1859395366551776726, 2336996331162082934, 1940398475524320638, 0, 9, 3048634959993970534, 2507904452943498718, 9, 2823446380101123758, 2481014495926906510, 2534899258702016054, 2877673855496331158, 0, 9, 9, 2129408913795706102, 1859061226686663790, 9, 9, 9, 9, 2408825372810579334, 2111394566825839814, 2435741331559427374, 9, 2012359132150680862, 9, 2039424710379867502, 1715007525362683078, 2138407042079730982, 1850045042360511622, 2210658029904801190, 2003308021150305558, 9, 2372910658712948246, 2021392796993768758, 2426839410543062470, 2102387127053135086, 0, 2399879900825599390, 2796688510508449670, 2336934827230477862, 0, 2733339332030750270, 2399800641499368766, 9, 2778542058934861574, 2363877157078519246, 2778410014460636822, 2408833894025956726, 0, 2301275071081603070, 2373279682302607334, 2868745550806007806, 0, 1841363015079415222, 1579969819386424630, 1634426259487567542, 1134263238966111694, 1787442939083271766, 1345861898089614718, 1850291109626514862, 2202152010383040430, 1661351143178317414, 2274103913866026814, 1787381435151650318, 1328357140398985110, 693042296620256894, 1562429774244638518, 1017213319882206750, 1355273219406802742, 2175164995788140542, 1571366682064686806, 2787047198331990014, 0, 1706044126184516854, 1922445228759428622, 1525935385591344438, 2057438739522407878, 1696992886335229174, 1931338224833891686, 2337039813411294950, 1904404536460176838, 2426997319310708374, 2012420438513954174, 1751466420406537966, 1255824772086967766, 1471909438651805086, 2292223165429215230, 1742432944541912718, 1895476003826699862, 2355379311374622598, 2760702478479962030, 0, 1912928534714494046, 2138068753275956178, 0, 1525733556488121430, 1832066128870509718, 1088972473822547174, 1291590347740130470, 1525918162772151606, 1651974860204362990, 1453675928090487966, 0, 9, 1904079647954168918, 9, 1462683032856071270, 9, 1850045102489947318, 9, 1760017167717026990, 1588757434143312990, 1868059492409560166, 9, 1822825944820378362, 2300334404425149454, 0, 2021419314121682262, 0, 2165411408434949278, 9, 2075418434695892230, 1877084378339478662, 2147423166276488374, 1967129905298517054, 17, 2480891522423606566, 2273523964432755822, 0, 1859043239364021350, 0, 701742070706056534, 998926714935569670, 21, 1237766856968506798, 1426873940593937758, 1151996299938147582, 539656267017563534, 801058293163191910, 1098234149889617414, 692725843430215062, 8284674403576838, 0, 1210542992014863550, 962739691321617542, 1408648478801988734, 1733012990340246782, 1579952235790355734, 1336608597209074870, 1715007336384277718, 1489704493181439094, 854837717570506046, 1106977578023243006, 1309841622285987254, 962897711758323006, 1498939892638551414, 1174522802110508278, 980885910967503842, 2156491285347831038, 0, 1868402265159077350, 17, 1643397870643687102, 1210806488258260478, 0, 0, 1967437373417041302, 1697019429232938238, 2057456477737307462, 1814077740683291830, 2445099884908613206, 17, 2508088595371699702, 2201580427546406158, 1805465747139047022, 1417919182890077614, 1940520804783336998, 1589011868006042974, 2445389447308808102, 1967656751756676702, 2553405280643182422, 2102703030487821838, 0, 1516726159665015966, 1642800475053034582, 2003237678176152678, 1125009646028008766, 1318629151143611622, 1778206895381728566, 0, 1525979460546488786, 2426532028325459482] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix661 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 2912537771486399774, 0, 9, 9, 9, 9, 9, 4286560644848859842, 0, 2138441960164044094, 3048413584622259758, 0, 2318080848515148570, 0, 9, 9, 9, 2534873059401739470, 9, 2480359839832943122, 0, 1859078449505823894, 9, 1679022176233270590, 0, 2165481193063959814, 1931136060723580014, 2580075700406562214, 2300615544394304694, 2093572668751072750, 1751088557774253342, 13, 2255763690548587966, 0, 1940283585149947102, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix698 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix699 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix699 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([3435476861989771250, 3390229905370158978] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix701 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 2948929773264189146] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix703 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([0, 2022111909883961954] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix705 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([2525305536244353474, 1450154903881974858] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix707 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix708 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix708 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([3933771134422800938] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix418 = some suffix709 := by
  have h12 : allH [] run_root_3 suffix709 = some suffix709 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add v.v) T1_10 T2_3 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix709 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0, 0, 5, 5, 5, 0, 2165922286396251510, 1760835685503213270, 729177638892146014, 2363196724320672258, 692613157600778450, 5, 1751837299420978718, 5, 5, 0, 5, 0, 2579838851417644478, 5, 5, 0, 1247495396255866838, 8645567468580390, 647566958878791874, 8531457560090142, 2472095507640491582, 1220473789801398014, 5, 1571113023186147810, 720389110061883390, 21, 782494399266299166, 7928135073966242, 2166166782560182270, 558444181082673078, 859555906466093510, 8636159773408218, 0, 5, 0, 2622963164630750570, 771861560222712454, 2010138930401908306, 5923730461336518, 5, 1812297146017465286, 0, 1917911074724762450, 0, 0, 0, 7260467951568890, 21, 27019887361840442, 8105448835289402, 0, 1116891195235897502, 833165305506570314, 2561126072770073826, 2785707687884597266, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_1.v).add v.v) T1_10 T2_3 T3_4 T4_1 v

theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix772 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix772 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix772 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix772 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_3 ([0, 2993198427602426754] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_4_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_1.l T5_4.l suffix775 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_1.l T5_4.l ([0, 2913105635685965030, 3363192361592036558, 3048442159238749702, 5, 5, 0, 27, 5, 27, 27, 27, 27, 51, 27, 5, 5, 27, 27, 5, 27, 27, 3264394721794989294, 5, 5, 2832110919155195310, 3408236776169413990, 0, 3148012733853786110, 2517377329731993438, 51, 27, 5, 27, 51, 27, 5, 27, 3409221237514231806, 27, 5, 27, 3755312426094960078, 27, 3111983825216086014, 1083, 51, 51, 1083, 1083, 51, 51, 5, 2922832795359682542, 3400213909477654526, 2877796773265965022, 5, 3476458744768896766, 51, 51, 0, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 3718127781452716770, 0, 1083, 1083, 51, 27, 1083, 51, 51, 27, 51, 27, 5, 27, 1083, 51, 51, 51, 1083, 1083, 51, 51, 5, 1083, 51, 51, 1083, 51, 51, 5, 3309483099624054166, 5, 3655402884842920602] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_4_1_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix877 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l ([2237935685028117902] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_4_1_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix878 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r ([1544065000892779598] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_4_1_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix879 = some suffix912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix912
  | decide +kernel

theorem ok_root_4_1_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix912 = some suffix941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix941
  | decide +kernel

theorem ok_root_4_1_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix941 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l ([2840639908551334322] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_4_1_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix942 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r ([1643066192263010482] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_4_1_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix943 = some suffix974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix974
  | decide +kernel

theorem ok_root_4_1_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix974 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_4_1_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l ([2850301625703079174] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_4_1_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r ([2228893309991435478] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_4_1_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix997 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l ([2940654946686631430] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_4_1_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix998 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r ([2273761974339689614] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_4_1_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix999 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_4_1_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r ([2876998726356834434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_4_1_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix1001 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_4_1_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix1017 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_4_1_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix1036 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l ([0, 583, 583, 1083, 27, 583, 583, 27, 27, 583, 583, 27, 27, 583, 583, 27, 27, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_4_1_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix1069 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 27, 583, 583, 27, 583, 583, 27, 27, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_4_1_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix1098 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 1083, 475, 51, 27, 1083, 27, 27, 27, 2364210996296204102, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_4_1_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix1131 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 583, 583, 27, 989919412601752790, 27, 583, 27, 27, 27, 583, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_4_1_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix1164 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l ([0, 583, 583, 1083, 27, 1083, 583, 1083, 583, 583, 27, 27, 583, 1083, 27, 583, 583, 583, 583, 583, 583, 1083, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_4_1_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix1194 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r ([0, 583, 27, 583, 583, 583, 583, 27, 27, 27, 27, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_4_1_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix1220 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 1083, 27, 27, 27, 1083, 1083, 51, 27, 27, 27, 27, 27, 1083, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_4_1_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix1253 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 583, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_4_1_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix1286 = some suffix1287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l ([2751345269990759918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1287
  | decide +kernel

theorem ok_root_4_1_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix1287 = some suffix1304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r ([0, 27, 583, 27, 27, 27, 27, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1304
  | decide +kernel

theorem ok_root_4_1_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix1304 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 2796732121648463870, 27, 27, 27, 27, 27, 27, 27, 3166018224659849214, 2715623450928029678, 3111983799404412910, 27, 5, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_4_1_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix1337 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 583, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_4_1_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix1370 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l ([0, 27, 27, 27, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_4_1_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix1381 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 583, 583, 27, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_4_1_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix1399 = some suffix1429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1429
  | decide +kernel

theorem ok_root_4_1_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix1429 = some suffix1462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1462
  | decide +kernel

theorem ok_root_4_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_1.l T5_4.r suffix876 = some suffix1462 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.l T3_4.l T4_1.l T5_4.r suffix877 = some suffix1462
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix878)
            · exact ok_root_4_1_4_b1_b0
            · exact ok_root_4_1_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
            · exact ok_root_4_1_4_b1_b2
            · exact ok_root_4_1_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
            · exact ok_root_4_1_4_b1_b4
            · exact ok_root_4_1_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix974)
            · exact ok_root_4_1_4_b1_b6
            · exact ok_root_4_1_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_4_1_4_b1_b8
            · exact ok_root_4_1_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_4_1_4_b1_b10
            · exact ok_root_4_1_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_4_1_4_b1_b12
            · exact ok_root_4_1_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_4_1_4_b1_b14
            · exact ok_root_4_1_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_4_1_4_b1_b16
            · exact ok_root_4_1_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_4_1_4_b1_b18
            · exact ok_root_4_1_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_4_1_4_b1_b20
            · exact ok_root_4_1_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
            · exact ok_root_4_1_4_b1_b22
            · exact ok_root_4_1_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
            · exact ok_root_4_1_4_b1_b24
            · exact ok_root_4_1_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
            · exact ok_root_4_1_4_b1_b26
            · exact ok_root_4_1_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_4_1_4_b1_b28
            · exact ok_root_4_1_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_4_1_4_b1_b30
            · exact ok_root_4_1_4_b1_b31

theorem ok_root_4_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_1.r T5_4.l suffix1462 = some suffix1606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_1.r T5_4.l ([0, 3602005994705526278, 3129471561674079878, 3093161143650074126, 3988282289221016306, 0, 4087853589534350210, 27, 4186985428886232066, 27, 27, 4609251204093024330, 27, 27, 27, 27, 51, 27, 51, 27, 51, 27, 51, 51, 51, 27, 51, 27, 5, 27, 27, 0, 4061531219723034166, 4609207146192828586, 4124405517122542886, 21, 51, 51, 51, 51, 51, 51, 51, 51, 51, 3462781545675234830, 3638571172188315414, 3889625378334972554, 4330916259668433746, 3701067074873859782, 0, 51, 51, 51, 51, 51, 27, 51, 51, 3346170808295972862, 27, 51, 51, 51, 27, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 3210359711552282526, 4123205105149287314, 0, 51, 27, 51, 51, 51, 51, 51, 51, 51, 27, 51, 27, 51, 27, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 3539386183127670494, 3764662491628650494, 4015602550454623018, 4573881250091113502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1606
  | decide +kernel

theorem ok_root_4_1_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix1607 = some suffix1640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1640
  | decide +kernel

theorem ok_root_4_1_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix1640 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_4_1_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix1672 = some suffix1698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l ([0, 9, 27, 27, 9, 27, 27, 27, 27, 9, 27, 9, 27, 9, 27, 27, 51, 9, 27, 27, 9, 9, 27, 27, 9, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1698
  | decide +kernel

theorem ok_root_4_1_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix1698 = some suffix1712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 9, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1712
  | decide +kernel

theorem ok_root_4_1_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix1712 = some suffix1745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix1745
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
