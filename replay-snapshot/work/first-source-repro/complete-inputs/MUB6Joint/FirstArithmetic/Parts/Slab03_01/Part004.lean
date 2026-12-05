import MUB6Joint.FirstArithmetic.Parts.Slab03_01.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_1_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_1.r T5_3.r suffix4497 = some suffix4497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4497
  | decide +kernel

theorem ok_root_8_1_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_1.l T5_3.l suffix4497 = some suffix4721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_1.l T5_3.l ([0, 0, 1217451528505608802, 1334773928904628762, 9, 510571010472905594, 535, 854137238458948498, 9, 500645761958611650, 9, 5364023057034066, 5531303384361754, 33497948882021338, 9, 9, 1663561711298459954, 9, 9, 9, 978325874227259202, 9, 0, 535, 535, 1570121884559743562, 1813466020971551122, 535, 535, 935606772264082258, 1309533367674346066, 536833086220167810, 573055659278244394, 772079586166536930, 835367638669712026, 5738226226236114, 535, 15756392464636842, 7074863382887274, 2325829437659301298, 535, 9, 2389803233230354010, 535, 535, 1939557310465382138, 2083980490645689906, 1550335915130062514, 535, 9, 1677452352791901994, 535, 535, 1159564637894928290, 1236372259603539706, 934823851291687642, 1115355482954283138, 0, 6510882093821038, 6976018428951806, 7939723616746830, 21, 7161989459856550, 21, 21, 6010569507466002, 21, 21, 1069271780950435802, 866824331335563758, 1309140967081936970, 6720936580528514, 7239957432166554, 422516299639884258, 239638666646677602, 221809132119451554, 493031729835829426, 6071712947849362, 21, 0, 551, 551, 8502802292841790, 450102173729037334, 551, 551, 8397419915046238, 8942957768703310, 775, 775, 7013006509935498, 7312253935225682, 21, 6811244889959162, 21, 21, 759, 759, 1417627640500549514, 1535231515876193922, 759, 551, 378227919733057834, 918730818616076282, 759, 775, 511327723580885002, 529676536833681210, 6344572035540962, 775, 7214810162743538, 7593222425290810, 7671300962806554, 8239306176030882, 104276243962259970, 293951139443632058, 348917495242000490, 6133500288289050, 0, 21, 5888072380394042, 21, 21, 21, 21, 5276564428998594, 5452683773970194, 6080947629926554, 6292208439175170, 21, 5940664431708090, 21, 21, 21, 5153788141611010, 21, 21, 21, 7118688677038106, 1902262013491717426, 0, 9, 2965560332452872806, 9, 2686363243187749502, 2848748053909471574, 9, 2678173951734186862, 9, 2307261417865978742, 9, 1937948501617222534, 2055235734824198790, 9, 9, 9, 3181952698972971014, 9, 9, 9, 1840276306740290762, 1060756651804800074, 0, 2425453252790542798, 759, 2317991135229289482, 2462409908773257974, 1921542134569099558, 759, 1904165289593750578, 2066796313610642086, 1532765221103043326, 759, 1551553272070735034, 1650878874736419782, 834874318729351846, 759, 1006899037517153498, 1061285409522328470, 2983829126112632838, 3020042928554074118, 2957528679185121510, 2776918397813661702, 2849161070238138374, 2822838109645856822, 2307524716542107846, 2415839943338950662, 9, 1983414922334466078, 2145835002966863878, 9, 2038363900694905102, 1160896378404946934, 9, 1235370089115698194, 9, 222112348221166930, 0, 761819295846036530, 807022581095858966, 9, 906976477346735282, 5249854489629706, 5478776187785894, 240399640362149282, 240646085585503378, 112597919176422778, 103687648760386698, 9, 239709911563986362, 21, 5136050212517146, 21, 9, 1730519439695179982, 9, 1226023810784325982, 1307286645002211334, 9, 1326030706931638782, 1085814826744476206, 599478946626277758, 9, 394436701107405938] ++ tail) = some tail from by
      intro tail
      rfl) suffix4721
  | decide +kernel

theorem ok_root_8_1_3_b9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.l suffix4722 = some suffix4755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.l ([0, 539, 539, 5, 5, 539, 539, 1588853533162084730, 1805096881349466298, 627349878464805290, 762801241272096994, 1024774064176110090, 5, 555, 555, 160549317604547274, 620118866642606514, 539, 539, 2516141671926838706, 5, 539, 539, 2237441699355956554, 2381706704237630626, 1487259840736453558, 1902246165060981850, 1776734000762181266, 1885031661260084714, 555, 555, 1326708306740016690, 1426086771863024970] ++ tail) = some tail from by
      intro tail
      rfl) suffix4755
  | decide +kernel

theorem ok_root_8_1_3_b9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.r suffix4755 = some suffix4783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.r ([0, 5, 5, 5, 1868148091815728858, 5, 5, 5, 1182049319490951130, 5, 340430789231826890, 962542040355182786, 5, 2957416120908255750, 5, 5, 3007405831940477234, 2769078866776518662, 2471814138603508786, 5, 2019603852911334246, 2127971903628243574, 5, 5, 1443627259386524006, 1606135318447706118, 1534472462010586178, 1678776946365830006] ++ tail) = some tail from by
      intro tail
      rfl) suffix4783
  | decide +kernel

theorem ok_root_8_1_3_b9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.l suffix4783 = some suffix4784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.l ([1273316262595794530] ++ tail) = some tail from by
      intro tail
      rfl) suffix4784
  | decide +kernel

theorem ok_root_8_1_3_b9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.r suffix4784 = some suffix4785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.r ([1525619322938987762] ++ tail) = some tail from by
      intro tail
      rfl) suffix4785
  | decide +kernel

theorem ok_root_8_1_3_b9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.l suffix4785 = some suffix4818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.l ([0, 771, 771, 918538425005513426, 1256335034151868850, 551, 771, 495393581856087042, 882703390093204170, 555, 555, 7664312269961978, 8056004575427178, 7101730422721194, 7427430409095730, 7760948317539138, 8099812445711066, 771, 771, 1715868309704054098, 1977077508545336482, 551, 771, 1328558843777472266, 1616789580379207226, 555, 555, 775, 593611462950868178, 775, 775, 775, 8556918311462410] ++ tail) = some tail from by
      intro tail
      rfl) suffix4818
  | decide +kernel

theorem ok_root_8_1_3_b9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.r suffix4818 = some suffix4851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.r ([0, 1193452803654449066, 1499697677141775946, 1508536810693728426, 5, 882704265189214530, 1184445543419561954, 17, 17, 7612801792256122, 13, 8504901604776338, 404909689730504786, 7797140967246194, 13, 8469488719567418, 8856770148219210, 771, 2382349874529685510, 2148214611944535030, 2256301269171917638, 771, 1968071389849461350, 1814948247275115890, 17, 521128645164982278, 1043770381675257862, 675169172459803446, 936606872419439118, 771, 116856042324729862, 144113808364745882, 603481107564721078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4851
  | decide +kernel

theorem ok_root_8_1_3_b9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.l suffix4851 = some suffix4852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.l ([8890955902465450] ++ tail) = some tail from by
      intro tail
      rfl) suffix4852
  | decide +kernel

theorem ok_root_8_1_3_b9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.r suffix4852 = some suffix4853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.r ([477380215828673406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4853
  | decide +kernel

theorem ok_root_8_1_3_b9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.l suffix4853 = some suffix4886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.l ([0, 4960798641654386, 113302473863743978, 87067327912819466, 132332245943048866, 5611399583508986, 5809552102197634, 6406982480300698, 6635887015107122, 4723226418629274, 13, 5479321243650818, 5611417257593546, 5268360415971866, 13, 21, 6029025039985210, 968844824115185306, 1041087342264772058, 1068869059045615498, 1141111517065664250, 275387530581591530, 293622132064109778, 519649927091316530, 564923611149903474, 463879085045843954, 391821765994727258, 392568806944917650, 446761673493497874, 4714361891956602, 4855305513453266, 5523173145487410, 5686072673314722] ++ tail) = some tail from by
      intro tail
      rfl) suffix4886
  | decide +kernel

theorem ok_root_8_1_3_b9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.r suffix4886 = some suffix4887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.r ([673318423808189294] ++ tail) = some tail from by
      intro tail
      rfl) suffix4887
  | decide +kernel

theorem ok_root_8_1_3_b9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.l suffix4887 = some suffix4888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.l ([538429594283079330] ++ tail) = some tail from by
      intro tail
      rfl) suffix4888
  | decide +kernel

theorem ok_root_8_1_3_b9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.r suffix4888 = some suffix4889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.r ([700884855353308442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4889
  | decide +kernel

theorem ok_root_8_1_3_b9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.l suffix4889 = some suffix4917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.l ([0, 6064165888428522, 6275460956793218, 21, 6925951310400026, 21, 21, 21, 21, 21, 13, 21, 5668419888858682, 5923781371995442, 6538687980234570, 6820390556436074, 6151955188393746, 6407256474945090, 6837599828305898, 7101662902609714, 5285875490277242, 5444359699547874, 21, 6108069828339610, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4917
  | decide +kernel

theorem ok_root_8_1_3_b9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.r suffix4917 = some suffix4936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.r ([0, 13, 7172430826277274, 13, 21, 6231945216582638, 13, 7146103687660882, 7489434825024518, 6697767936918850, 13, 7383339658749522, 7691426219091258, 13, 6301738459965170, 13, 13, 21, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4936
  | decide +kernel

theorem ok_root_8_1_3_b9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.l suffix4936 = some suffix4937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.l ([7488451085076066] ++ tail) = some tail from by
      intro tail
      rfl) suffix4937
  | decide +kernel

theorem ok_root_8_1_3_b9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.r suffix4937 = some suffix4938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.r ([7889004138816642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4938
  | decide +kernel

theorem ok_root_8_1_3_b9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.l suffix4938 = some suffix4969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.l ([0, 3100870786032091534, 3209159667616882862, 2912229508789318494, 3002468798902620854, 3020157690431692822, 3047364272143589382, 2804494789654770310, 2912805670062043550, 2415532664315101870, 2514796728689328606, 9, 2407325703366177678, 2172558186762985838, 2289898265247522878, 2101177496750080870, 2191460758738567814, 3335022576125247502, 1, 9, 3182111260357345286, 1, 3128533914471506126, 3200750009982353414, 9, 1, 9, 2695072122512064518, 1, 9, 2650704483370713286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4969
  | decide +kernel

theorem ok_root_8_1_3_b9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.r suffix4969 = some suffix4999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.l T5_3.r.r ([0, 3263396583308095494, 1, 5, 5, 1, 1, 2994072988242358454, 1, 2605071194584793358, 1, 2479541781697131246, 5, 2389232680951209990, 1, 2272728033969238438, 2335972131777278166, 1, 1, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4999
  | decide +kernel

theorem ok_root_8_1_3_b9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.l suffix4999 = some suffix5000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.l ([1894539945759879942] ++ tail) = some tail from by
      intro tail
      rfl) suffix5000
  | decide +kernel

theorem ok_root_8_1_3_b9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.r suffix5000 = some suffix5001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.l T4_1.l.r T5_3.r.r ([1921729073018245542] ++ tail) = some tail from by
      intro tail
      rfl) suffix5001
  | decide +kernel

theorem ok_root_8_1_3_b9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.l suffix5001 = some suffix5034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.l ([0, 763, 763, 2615875498350272942, 2769341135171915854, 767, 779, 2256299633512120686, 2418429709312565534, 763, 763, 1750230900040876718, 1849600551891100022, 775, 775, 1124740604972966406, 1192765422288207902, 3047214317354278918, 1, 3056801573961826310, 3056850257164361734, 2894338100075921414, 1, 2885976860185722886, 2904026803567591430, 2497142411263221766, 1, 2416605005980041374, 2488838702157848582, 2263166285056376838, 1, 2146687957978062854, 2254906547817783302] ++ tail) = some tail from by
      intro tail
      rfl) suffix5034
  | decide +kernel

theorem ok_root_8_1_3_b9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.r suffix5034 = some suffix5067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.l T5_3.r.r ([0, 3043561025519722502, 1, 2814421463829524486, 1, 2615867684308361222, 1, 2508502083860291782, 2571552787755196494, 2110334950436790278, 1, 1939958640799793198, 2066156376116224006, 1750398857837494278, 1, 1490091241656352774, 1706273025736261638, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5067
  | decide +kernel

theorem ok_root_8_1_3_b9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.l suffix5067 = some suffix5068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.l ([1255780563979551078] ++ tail) = some tail from by
      intro tail
      rfl) suffix5068
  | decide +kernel

theorem ok_root_8_1_3_b9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.r suffix5068 = some suffix5069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_8.l.r T4_1.l.r T5_3.r.r ([1408991470409719814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5069
  | decide +kernel

theorem ok_root_8_1_3_b9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.l suffix5069 = some suffix5098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.l ([0, 1748222075117577198, 1829454131616449326, 9, 9, 1397082144750625502, 1478345021934830030, 1415883329728414810, 1488134583841547158, 1103469002050979138, 1171163854208836762, 9, 9, 698250734733173842, 743436427796906862, 9, 816351125507695802, 9, 2343053175640179038, 9, 2090860289521688798, 1, 9, 9, 9, 9, 9, 1540889641369780574, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5098
  | decide +kernel

theorem ok_root_8_1_3_b9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.r suffix5098 = some suffix5099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.l T5_3.r.r ([1479382995270492326] ++ tail) = some tail from by
      intro tail
      rfl) suffix5099
  | decide +kernel

theorem ok_root_8_1_3_b9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.l suffix5099 = some suffix5100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.l ([1254396012552061902] ++ tail) = some tail from by
      intro tail
      rfl) suffix5100
  | decide +kernel

theorem ok_root_8_1_3_b9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.r suffix5100 = some suffix5101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.l T4_1.l.r T5_3.r.r ([1344705722949190286] ++ tail) = some tail from by
      intro tail
      rfl) suffix5101
  | decide +kernel

theorem ok_root_8_1_3_b9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.l suffix5101 = some suffix5134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.l ([0, 852269898350379462, 897548031995215934, 961230925136462790, 1024527782322799286, 5756123625410814, 267387260204634118, 222913351031186262, 214240643829318094, 94821384562463606, 85990339096351294, 257887170938266850, 276104042795901950, 5303339113198642, 5497042071122726, 6002203524089138, 6213468628403274, 1838843445430362118, 1, 1767392421125333390, 1839643658058645662, 1532827360312938502, 1713261693509840902, 1389301132889309390, 1506623567522447366, 1140016472206356774, 1, 9, 1199446982652371390, 626676625164750878, 906304404841828358, 708519387357757950, 744759428048142558] ++ tail) = some tail from by
      intro tail
      rfl) suffix5134
  | decide +kernel

theorem ok_root_8_1_3_b9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.r suffix5134 = some suffix5167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.l T5_3.r.r ([0, 1163665055731482630, 1, 1087842257464959374, 1160163923271925862, 700146206058262534, 1, 223626349961748502, 647167063342702598, 95226477287747806, 13, 303345714684240638, 348628164771176942, 5730344635879918, 13, 6451134913438526, 6706419171082766, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1244667825728454870, 1, 1, 1, 853083425185005574, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5167
  | decide +kernel

theorem ok_root_8_1_3_b9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.l suffix5167 = some suffix5168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.l ([547893726519607926] ++ tail) = some tail from by
      intro tail
      rfl) suffix5168
  | decide +kernel

theorem ok_root_8_1_3_b9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.r suffix5168 = some suffix5169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_8.l.r T4_1.l.r T5_3.r.r ([674276300300107974] ++ tail) = some tail from by
      intro tail
      rfl) suffix5169
  | decide +kernel

theorem ok_root_8_1_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_1.l T5_3.r suffix4721 = some suffix5169 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.l T2_1.r T3_8.l T4_1.l T5_3.r suffix4722 = some suffix5169
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4938)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4853)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4785)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4783)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4755)
            · exact ok_root_8_1_3_b9_b0
            · exact ok_root_8_1_3_b9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4784)
            · exact ok_root_8_1_3_b9_b2
            · exact ok_root_8_1_3_b9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4851)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4818)
            · exact ok_root_8_1_3_b9_b4
            · exact ok_root_8_1_3_b9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4852)
            · exact ok_root_8_1_3_b9_b6
            · exact ok_root_8_1_3_b9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4889)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4887)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4886)
            · exact ok_root_8_1_3_b9_b8
            · exact ok_root_8_1_3_b9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4888)
            · exact ok_root_8_1_3_b9_b10
            · exact ok_root_8_1_3_b9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4936)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4917)
            · exact ok_root_8_1_3_b9_b12
            · exact ok_root_8_1_3_b9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4937)
            · exact ok_root_8_1_3_b9_b14
            · exact ok_root_8_1_3_b9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5069)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5001)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4969)
            · exact ok_root_8_1_3_b9_b16
            · exact ok_root_8_1_3_b9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5000)
            · exact ok_root_8_1_3_b9_b18
            · exact ok_root_8_1_3_b9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5067)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5034)
            · exact ok_root_8_1_3_b9_b20
            · exact ok_root_8_1_3_b9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5068)
            · exact ok_root_8_1_3_b9_b22
            · exact ok_root_8_1_3_b9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5101)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5099)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5098)
            · exact ok_root_8_1_3_b9_b24
            · exact ok_root_8_1_3_b9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5100)
            · exact ok_root_8_1_3_b9_b26
            · exact ok_root_8_1_3_b9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5167)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5134)
            · exact ok_root_8_1_3_b9_b28
            · exact ok_root_8_1_3_b9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5168)
            · exact ok_root_8_1_3_b9_b30
            · exact ok_root_8_1_3_b9_b31

theorem ok_root_8_1_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_1.r T5_3.l suffix5169 = some suffix5170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_1.r T5_3.l ([458207885890979818] ++ tail) = some tail from by
      intro tail
      rfl) suffix5170
  | decide +kernel

theorem ok_root_8_1_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_1.r T5_3.r suffix5170 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_1.r T5_3.r ([909653504690268378] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_8_1_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_1.l T5_3.l suffix5171 = some suffix5230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_1.l T5_3.l ([0, 7398942932351410, 0, 21, 8081583364214054, 21, 21, 21, 21, 8018878084004314, 551, 8959360770091794, 567450184135141842, 8010295909055362, 8555842030050098, 252198316780211090, 21, 6986797459454090, 21, 21, 21, 8239202045110490, 21, 21, 484928933884589442, 0, 1124998315209708198, 1310481640060669958, 1364146492480439722, 1544730479543002234, 683769013628565098, 837524916663219458, 1143910283570841346, 15535776699773894, 88051007824589334, 34552260275815810, 8045379898287094, 5, 7258883739334002, 8027949767820986, 13, 2615325423779819526, 2516997628511019206, 13, 2201622594107371526, 13, 1479222681172561926, 1740757206597898246, 1461937950512030254, 1552361881269543054, 5, 5, 620806693361217550, 8950445413106614, 350600042505041090, 6651791206282738, 7109574590346110, 7531512352965890, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5230
  | decide +kernel

theorem ok_root_8_1_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_1.l T5_3.r suffix5230 = some suffix5343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_1.l T5_3.r ([0, 0, 8583217806544142, 153120892788976742, 234184828492475662, 17, 21, 21, 7576757278780154, 21, 21, 767, 1058343821801718294, 990788948162308306, 17, 216170317128833642, 729580983777331506, 17, 17, 8064262441264938, 7770164463306450, 8055196628338882, 8477640778205162, 21, 7849139672062154, 21, 21, 432344200393278246, 8732315729290978, 243192673326310634, 8618025174611698, 261207078766290234, 7444426643875338, 7897725998179402, 21, 8020596833060210, 0, 767, 1526717818621092518, 1832961405001540590, 2031120213497070446, 1274515384513926202, 1634803831218025398, 1454659147124762186, 17, 178659870961004550, 773443125035601926, 8670134296723966, 378299915625111758, 70758127972119594, 134323394433774230, 8503127492699538, 72055156974093362, 2705538557219291142, 2759665637518893062, 2652290704384163846, 2715323979100381190, 2390871127774195718, 2517016357098409990, 2274313618670084526, 2400414897568923990, 1939162129553920006, 2083471028980277254, 1750731667131760646, 1939984315427799046, 1399090684811423750, 1660502039307259910, 1080279957595508742, 1418111927060480006, 0, 2274288917281218566, 1, 17, 17, 1859984156103934758, 17, 1174443974693269510, 1, 864689009947918478, 1175437624527962158, 161952283007905918, 648420345006018566, 558444199920853902, 17, 1, 1, 1, 17, 1, 17, 17, 1, 1, 2066155731176169478, 1, 1, 1, 1652317034574995462, 1, 495393076565868910, 855646583677509638, 342270713333207486, 846674541411659934, 243191281716589550, 17, 7628965002072238, 557297023815843846, 7914537603310278, 8310757026750574, 7857327595541310, 8337066751824118, 21, 8336835217203918] ++ tail) = some tail from by
      intro tail
      rfl) suffix5343
  | decide +kernel

theorem ok_root_8_1_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_1.r T5_3.l suffix5343 = some suffix5344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_1.r T5_3.l ([8080812396889858] ++ tail) = some tail from by
      intro tail
      rfl) suffix5344
  | decide +kernel

theorem ok_root_8_1_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_1.r T5_3.r suffix5344 = some suffix5347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_1.r T5_3.r ([0, 8116624580101234, 8389690128073342] ++ tail) = some tail from by
      intro tail
      rfl) suffix5347
  | decide +kernel

theorem ok_root_8_1_3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_1.l T5_3.l suffix5347 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_1.l T5_3.l ([2696521488452907470] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_8_1_3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_1.l T5_3.r suffix5348 = some suffix5349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_1.l T5_3.r ([4610569149953069438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5349
  | decide +kernel

theorem ok_root_8_1_3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_1.r T5_3.l suffix5349 = some suffix5349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5349
  | decide +kernel

theorem ok_root_8_1_3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_1.r T5_3.r suffix5349 = some suffix5349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5349
  | decide +kernel

theorem ok_root_8_1_3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_1.l T5_3.l suffix5349 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_1.l T5_3.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_8_1_3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_1.l T5_3.r suffix5350 = some suffix5355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_1.l T5_3.r ([0, 2579811481053822982, 1, 2364376788424822790, 2373050848465055750] ++ tail) = some tail from by
      intro tail
      rfl) suffix5355
  | decide +kernel

theorem ok_root_8_1_3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_1.r T5_3.l suffix5355 = some suffix5355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5355
  | decide +kernel

theorem ok_root_8_1_3_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_1.r T5_3.r suffix5355 = some suffix5355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5355
  | decide +kernel

theorem ok_root_8_1_3_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_1.l T5_3.l suffix5355 = some suffix5360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_1.l T5_3.l ([0, 2515323669512019974, 2209535982014701574, 9, 1479320297154834438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5360
  | decide +kernel

theorem ok_root_8_1_3_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_1.l T5_3.r suffix5360 = some suffix5378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_1.l T5_3.r ([0, 2461483282036981766, 1, 2236752073537732614, 2236681308911157254, 1, 2020921660229623814, 2038883762982232070, 1947501677047390214, 1, 9, 9, 1686794043556233222, 1, 1371946527196700678, 1534155536048627718, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5378
  | decide +kernel

theorem ok_root_8_1_3_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_1.r T5_3.l suffix5378 = some suffix5378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5378
  | decide +kernel

theorem ok_root_8_1_3_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_1.r T5_3.r suffix5378 = some suffix5379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_1.r T5_3.r ([1561493904905797638] ++ tail) = some tail from by
      intro tail
      rfl) suffix5379
  | decide +kernel

theorem ok_root_8_1_3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_1.l T5_3.l suffix5379 = some suffix5385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_1.l T5_3.l ([0, 1813702522837708806, 1426704872022995414, 988937793004220422, 548121187989082238, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5385
  | decide +kernel

theorem ok_root_8_1_3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_1.l T5_3.r suffix5385 = some suffix5410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_1.l T5_3.r ([0, 1966852066939748358, 1, 1679074312162287622, 1796027791798804486, 1553043830242709510, 1769120482238550022, 1116774655101186054, 1427216072082096134, 1344933673164673030, 1, 962532119445020678, 1237260827537948678, 809453660256497670, 1174307128923590662, 278507999771185158, 773798877792813062, 1, 1, 1, 1, 1, 5, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5410
  | decide +kernel

theorem ok_root_8_1_3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_1.r T5_3.l suffix5410 = some suffix5410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5410
  | decide +kernel

theorem ok_root_8_1_3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_1.r T5_3.r suffix5410 = some suffix5411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_1.r T5_3.r ([1044041175162036230] ++ tail) = some tail from by
      intro tail
      rfl) suffix5411
  | decide +kernel

theorem ok_root_8_1_3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add T4_1.v).add T5_3.v) T1_3 T2_1 T3_8 T4_1 T5_3 suffix4192 = some suffix5411 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_1 T3_8 T4_1 T5_3 suffix4193 = some suffix5411
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5347)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4497)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4436)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4435)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4318)
            · exact ok_root_8_1_3_b0
            · exact ok_root_8_1_3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4435)
            · exact ok_root_8_1_3_b2
            · exact ok_root_8_1_3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4497)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4462)
            · exact ok_root_8_1_3_b4
            · exact ok_root_8_1_3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4497)
            · exact ok_root_8_1_3_b6
            · exact ok_root_8_1_3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5171)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5169)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4721)
            · exact ok_root_8_1_3_b8
            · exact ok_root_8_1_3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5170)
            · exact ok_root_8_1_3_b10
            · exact ok_root_8_1_3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5343)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5230)
            · exact ok_root_8_1_3_b12
            · exact ok_root_8_1_3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5344)
            · exact ok_root_8_1_3_b14
            · exact ok_root_8_1_3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5355)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5349)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5349)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5348)
            · exact ok_root_8_1_3_b16
            · exact ok_root_8_1_3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5349)
            · exact ok_root_8_1_3_b18
            · exact ok_root_8_1_3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5355)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5350)
            · exact ok_root_8_1_3_b20
            · exact ok_root_8_1_3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5355)
            · exact ok_root_8_1_3_b22
            · exact ok_root_8_1_3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5379)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5378)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5360)
            · exact ok_root_8_1_3_b24
            · exact ok_root_8_1_3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5378)
            · exact ok_root_8_1_3_b26
            · exact ok_root_8_1_3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5410)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5385)
            · exact ok_root_8_1_3_b28
            · exact ok_root_8_1_3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5410)
            · exact ok_root_8_1_3_b30
            · exact ok_root_8_1_3_b31

theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix5411 = some suffix5485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_4 ([0, 0, 5, 2346374068070740382, 1, 1, 0, 2301020733752606726, 0, 1841048064689705134, 5, 1211291655056887814, 828661300128338438, 862953590842143126, 5, 8153694199095334, 8293933797798550, 2218747106331680774, 1930868505725956254, 1948917984418111494, 1598019801221103622, 1614790115536101382, 1407949786397548958, 1336059308799967238, 890589974378315782, 1115800767640838150, 1633890856573468678, 881789693904752966, 0, 882704412254863846, 17, 8381816048484926, 8355106107687910, 1652106898702647302, 1211149874156584966, 1193355359422414854, 971711820939657222, 458670882729058310, 791884529976418310, 395796365746163718, 8680192116130022, 1053348454507560966, 8671723014422702, 2218913750551863302, 2021093749708914694, 0, 1, 1, 1, 1, 1786102355211026438, 1, 1, 1, 1, 1, 1552363817971236870, 1579411812562509830, 0, 1, 1, 1, 17, 1, 1, 1, 1, 1070975146672201734, 1, 1, 1, 1, 1246457383109287942, 1345466334974230534] ++ tail) = some tail from by
      intro tail
      rfl) suffix5485
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_01
