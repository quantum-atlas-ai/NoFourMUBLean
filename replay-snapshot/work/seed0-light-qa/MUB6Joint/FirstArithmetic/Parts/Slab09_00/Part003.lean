import MUB6Joint.FirstArithmetic.Parts.Slab09_00.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_5.v).add v.v) T1_9 T2_0 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix3230 = some suffix3373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([0, 2351203125192688166, 3810172826227249562, 0, 0, 1972583040414820826, 2116927725940966626, 1639800882769815634, 9, 17, 1873522179700263194, 1729398453230012018, 1351350887760398594, 17, 0, 9, 1486458644652829466, 9, 1040857376831007402, 1288142154712492874, 9, 17, 1891518882617158490, 0, 1856334957532578750, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1955185218988278702, 9, 2144178494569555106, 1684951803777861586, 9, 1640624176460669678, 1181335921607722586, 1730401293733896838, 9, 1, 1523297412373915346, 1, 9, 1522822371811992914, 1149199292672165874, 1675786240489891082, 9, 1810709820594677250, 1432574371504269458, 17, 1334111120962397330, 969438109422339898, 1468990256746488842, 9, 1288907921611311026, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1112994556612495946, 9, 9, 9, 9, 9, 960268156676467074, 9, 9, 9, 1631049199709717706, 1279812160131557330, 1964034303315937130, 2283582799305873658, 1630336802073692474, 1927547748280494530, 1549245190912805902, 17, 0, 1315463335036077626, 986902674808752250, 17, 17, 825186607674533826, 9, 1086412591700814058, 1622094716883535106, 9, 1909832683623876666, 1504614201557068426, 17, 0, 1122035960986995926, 1414137167648025886, 582224757325703850, 977860188101970914, 9, 1540238051535916262, 645196098940815986, 1049856175129013218, 9, 194799680521555958] ++ tail) = some tail from by
      intro tail
      rfl) suffix3373
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix3373 = some suffix3374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([2877805637301683634] ++ tail) = some tail from by
      intro tail
      rfl) suffix3374
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix3374 = some suffix3375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([1770818300336582654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3375
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix3375 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([0, 3442267437956192754] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix3377 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix3377 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix3377 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix3377 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix3377 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix3377 = some suffix3378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([6996464171175750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3378
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix3378 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([0, 0, 9, 9, 1105856721354641406, 2119017511005597462, 1299309358555709438, 0, 682377499468865534, 7382003001396686, 700752365398355966] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

noncomputable def run_root_5_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_5.v).add T4_11.v).add v.v) T1_9 T2_0 T3_5 T4_11 v

theorem ok_root_5_11_0 : run_root_5_11 T5_0 suffix3389 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5_11_1 : run_root_5_11 T5_1 suffix3389 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5_11_2 : run_root_5_11 T5_2 suffix3389 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5_11_3 : run_root_5_11 T5_3 suffix3389 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5_11_4 : run_root_5_11 T5_4 suffix3389 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5_11_5 : run_root_5_11 T5_5 suffix3389 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5_11_6 : run_root_5_11 T5_6 suffix3389 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5_11_7 : run_root_5_11 T5_7 suffix3389 = some suffix3401 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_11 T5_7 ([0, 0, 3699402851294089766, 0, 3733967160686792710, 3152527258559676910, 2991695846877315078, 2801888959337537542, 2440959019401028778, 2116699881961120374, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3401
  | decide +kernel

theorem ok_root_5_11_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.l T3_5.l T4_11.l T5_8.l suffix3402 = some suffix3593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.l T3_5.l T4_11.l T5_8.l ([0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 88253839821328382, 9, 9, 9, 9, 9, 9, 7180852854038046, 9, 9, 6847069705076318, 9, 9, 1, 9, 9, 9, 6679432929602950, 9, 9, 0, 9, 1979, 4473950944147861982, 1979, 9, 3627353984628893122, 4608672257373376918, 2279, 9, 1979, 4213086549574729734, 1979, 2596373560696903290, 4320733248052068422, 2279, 9, 1604117092287588930, 3832571783244665478, 2263, 9, 3841578965893444390, 2431951785148655762, 952014339862260194, 2622203288478475306, 2263, 1657852427003807898, 0, 1979, 2007, 1979, 2007, 2007, 2007, 2007, 2007, 1979, 6846395487993486, 1979, 1979, 2007, 2007, 1979, 1979, 5540531226857366, 6010354125475670, 972785672185519778, 14379536466784254, 220684995451047878, 5399464073949150, 1139418276294790422, 193917012355747838, 6240182387850582, 6371441093299670, 2263, 5966632133676598, 32673086487182734, 5984761148227110, 4670664859205150, 5470039743426206, 9, 1505859863070097406, 3071604476379433522, 0, 2261220426209774710, 2063347274974216190, 3359693358923385806, 2007, 2422989373651995602, 914309260887588862, 2485994800765676250, 1405130551653199406, 1415656403405904674, 122938223956598574, 2007, 2007, 1694492552386067162, 554910048795500134, 1828707738273061682, 499969635211288462, 1103390376654908766, 166931316071608318, 1585274759738756090, 644022154758385398, 562957966971735870, 17, 17, 617828776776596630, 5505743738986134, 716081033250594014, 4863517707165486, 4951968162545462, 1188958822183263262, 292742222028824310, 322372056840675086, 0, 1444067783548631098, 2983964604063625926, 1241704245204359258, 2100731312372749994, 1425789202246670330, 762731215186278762, 0, 466548706720619434, 7013903930490214, 1979, 6732253103521190, 916574521035594450, 177860702319418670, 925150755038436050, 96435209435618742, 727774879901817538, 187254775031536750, 709593372993526442, 115047596065561774, 493288512171285482, 1060627939206371858, 484105356872522758, 6592206953839726, 6600401776975118, 6169917481507966, 6336411813567806, 6328015168879934, 32699475545848982, 5984881893424510, 42585871559433186, 6591717671566510, 6345710752586974, 1078369709528718830, 2171935685622217026, 0, 1227023896922823258, 528860084193729694, 1298606570979990098, 510449836038823166, 780797849280453718, 1532485948518963778, 798398823121558702, 5, 5, 754101509481831338, 5, 6002860609363342, 545850348238093298, 5576207441780198, 167345343325830654, 231297105413545126, 1077745682714856426, 5967596224679902, 1157433794616888106, 4749218516283390, 581720469768015870, 1864498507270802178, 959274750894870182, 680975928386562618, 5642100226727326, 49724313741320078] ++ tail) = some tail from by
      intro tail
      rfl) suffix3593
  | decide +kernel

theorem ok_root_5_11_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.l T4_11.l T5_8.r suffix3593 = some suffix3680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.l T4_11.l T5_8.r ([0, 448198942989447166, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1, 6080766803902318, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 21, 1, 1, 1, 1, 1, 807862717452894206, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5601740829868014, 1, 1, 1, 158284611464888318, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6864292565901150, 6327581410623278, 1, 303644729067708358, 1, 510220776842993438, 1, 6239533051752270, 5513718844280742, 1, 248862437818101758, 401215026185334782, 1, 5984559460990446, 5347208224735094, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3680
  | decide +kernel

theorem ok_root_5_11_8_b2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.l suffix3681 = some suffix3710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.l ([0, 4608139424125669766, 1987, 4490236216150585838, 3431749068634437282, 4607849514159911334, 1987, 3440756766247417474, 4257163154060640262, 1987, 4301288227164360710, 1987, 4418945578665623558, 1987, 4454138283629109254, 1987, 3377707212799931498, 1987, 17, 2395921696108411026, 2513015921814759522, 2918341172464739094, 1987, 2900325850864731194, 1987, 3161535518016258918, 1981592029718480930, 17, 2242800133846878162] ++ tail) = some tail from by
      intro tail
      rfl) suffix3710
  | decide +kernel

theorem ok_root_5_11_8_b2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.r suffix3710 = some suffix3743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.r ([0, 1987, 2011, 2260812685177666370, 1085372689229668230, 2011, 2007, 2495000492882397746, 1576265817277459854, 1979, 1979, 1987, 1991, 1979, 1979, 1987, 2011, 1837475633344838798, 229918622358188030, 1612295043554372514, 779128777965555358, 1612295696229534642, 725086286710525630, 17, 1224985553265929550, 2263, 5416618999516838, 1987, 22691785396449062, 842180981029350478, 4757333323599662, 1414137536571255554, 571964149041237502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3743
  | decide +kernel

theorem ok_root_5_11_8_b2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.l suffix3743 = some suffix3753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.l ([0, 3188554526042396426, 3940656651588506006, 2963375086258730490, 17, 2918338815245612626, 17, 3089476245116421610, 17, 2179749129308850154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3753
  | decide +kernel

theorem ok_root_5_11_8_b2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.r suffix3753 = some suffix3776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.r ([0, 2404927787605776986, 1594279421377953158, 17, 1891517628009966678, 1954568332198636066, 887214740095995438, 2206769687959714154, 1450164534402485374, 2251806379874961762, 1405129306835004574, 17, 1774424244208855946, 17, 1261013774851992878, 17, 1450165698002733778, 653028246575001006, 17, 1161934780962049126, 17, 1112395743347510430, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3776
  | decide +kernel

theorem ok_root_5_11_8_b2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.l suffix3776 = some suffix3777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.l ([3913636135193974610] ++ tail) = some tail from by
      intro tail
      rfl) suffix3777
  | decide +kernel

theorem ok_root_5_11_8_b2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.r suffix3777 = some suffix3801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.r ([0, 2522022837752244834, 3026425561433193894, 17, 1837475059437194374, 17, 17, 2015, 2007, 2233792702827039162, 1306050879502757142, 2125707054765173354, 1148425627000225206, 17, 1585274270971817062, 17, 1157432099962064262, 1324066183948176250, 445864020915949166, 17, 1022324300555382022, 17, 887216827154976142, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3801
  | decide +kernel

theorem ok_root_5_11_8_b2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.l suffix3801 = some suffix3802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3802
  | decide +kernel

theorem ok_root_5_11_8_b2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.r suffix3802 = some suffix3803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.r ([2044641200993667810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3803
  | decide +kernel

theorem ok_root_5_11_8_b2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.l suffix3803 = some suffix3830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.l ([0, 3415580092923158694, 1987, 3626426308606599174, 1987, 3617951805168926950, 2279, 3860376192311738374, 1987, 2659476733329691326, 1497460000493147866, 3037084211058057342, 1995, 1929506566231332410, 3316096281638604958, 2217015663162463418, 2216782566056649770, 2263, 2513017275714339518, 1987, 1441741218358573058, 2837276414348968686, 1774426584973272922, 735656841400522938, 2054600203504337822, 851998331860842426, 1396749202985998106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3830
  | decide +kernel

theorem ok_root_5_11_8_b2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.r suffix3830 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.r ([0, 1979, 1979, 1987, 1991, 1979, 1979, 1987, 2011, 601190374504929946, 6697210842553590, 1995, 6265949200481526, 1051260186372610514, 375711094288686166, 978472680502081914, 357212756421868654, 2263, 5949212182166894, 1987, 5425604465044910, 302303832925789222, 5514162369912262, 797259454710197042, 302320398615301454, 6143632709180354, 6327723388083390, 230821953484274474, 5940528034929854, 312071988623448914, 6011382134971638, 617845863163140762, 185763709279894686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_5_11_8_b2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.l suffix3863 = some suffix3894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.l ([0, 3706778060472393734, 1987, 3571361680362369310, 2720180947464807706, 3913767987716784134, 2909332999271195786, 17, 2918339631531992330, 3234569144063811590, 1995, 3333076074684170246, 2422970516880155502, 3491116121910345734, 2594196479124980414, 1, 2774225126867051366, 2648124388312327078, 1765418565397333842, 17, 2062655676813469458, 17, 2107692274323334922, 2323866117713183214, 1315367114883163858, 2522023667859563222, 1711375473300317762, 2702168468972290574, 1711376276517094970, 17, 2071663559210657290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3894
  | decide +kernel

theorem ok_root_5_11_8_b2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.r suffix3894 = some suffix3927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.r ([0, 1987, 1991, 1801446211642263794, 1049714174921583618, 1987, 1991, 2143720169600764002, 1351121493557332874, 1995, 1991, 1765993666240501066, 9, 833252899852199826, 753102462148025242, 1810647904346089394, 1122001377910328010, 869263503391664858, 356301385838120198, 1369101068262574562, 761317145448754238, 1324065699045091874, 680279350319877270, 1702367663816386922, 1076367084035795922, 653742070247516730, 194673606051212382, 1040673002475088242, 554618185016118186, 995725607080987082, 509670708017720314, 1333125752385407250, 833586507143523154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3927
  | decide +kernel

theorem ok_root_5_11_8_b2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.l suffix3927 = some suffix3928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.l ([2260815654217594722] ++ tail) = some tail from by
      intro tail
      rfl) suffix3928
  | decide +kernel

theorem ok_root_5_11_8_b2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.r suffix3928 = some suffix3960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.r ([0, 1342776333083613794, 419722500721647030, 1711376104591972778, 2015, 1639714884226677338, 752672368391888230, 1981592047614466466, 1112528891962563774, 1361744755146365306, 717738469803170786, 1406028892212304154, 681159883038506006, 5, 5, 1666965060351695154, 933062558217165830, 689270525050362826, 239340926626446758, 1206972748733196994, 599276696613412102, 1031333007593970594, 509293133147094398, 17, 824201741608049918, 699139715483310826, 167833311740222710, 923800529963252322, 464731954097945702, 410777097456327894, 1148699148024126082, 689665765120859230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3960
  | decide +kernel

theorem ok_root_5_11_8_b2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.l suffix3960 = some suffix3961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.l ([2314857990795495034] ++ tail) = some tail from by
      intro tail
      rfl) suffix3961
  | decide +kernel

theorem ok_root_5_11_8_b2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.r suffix3961 = some suffix3988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.r ([0, 2107692094110410954, 1243053433420090382, 17, 1657331401438948098, 17, 1522224013937757114, 17, 1747695086923929666, 1041034028834872154, 2089677807580366746, 1369400565130685090, 1963577778314541186, 1243397138177186658, 17, 1549254511083858626, 1639317775838800346, 959274043504553046, 17, 17, 1261156699097565610, 770624580096072658, 1639317861964581098, 1058511599382768450, 1504210401499265474, 959529615574834146, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3988
  | decide +kernel

theorem ok_root_5_11_8_b2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.l suffix3988 = some suffix3989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.l ([1702368363002906954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3989
  | decide +kernel

theorem ok_root_5_11_8_b2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.r suffix3989 = some suffix3990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.l T5_8.l.r ([887216560398109934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3990
  | decide +kernel

theorem ok_root_5_11_8_b2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.l suffix3990 = some suffix3991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3991
  | decide +kernel

theorem ok_root_5_11_8_b2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.r suffix3991 = some suffix3992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.l T4_11.r.r T5_8.l.r ([1414137313400752922] ++ tail) = some tail from by
      intro tail
      rfl) suffix3992
  | decide +kernel

theorem ok_root_5_11_8_b2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.l suffix3992 = some suffix3993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3993
  | decide +kernel

theorem ok_root_5_11_8_b2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.r suffix3993 = some suffix3994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.l T5_8.l.r ([1486195336557497430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3994
  | decide +kernel

theorem ok_root_5_11_8_b2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.l suffix3994 = some suffix3994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3994
  | decide +kernel

theorem ok_root_5_11_8_b2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.r suffix3994 = some suffix3994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.l T3_5.l.r T4_11.r.r T5_8.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3994
  | decide +kernel

theorem ok_root_5_11_8_b2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.l suffix3994 = some suffix3995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.l ([914239245451274306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3995
  | decide +kernel

theorem ok_root_5_11_8_b2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.r suffix3995 = some suffix3996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.l T5_8.l.r ([320229686390123542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3996
  | decide +kernel

theorem ok_root_5_11_8_b2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.l suffix3996 = some suffix3997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.l ([1450166862483490538] ++ tail) = some tail from by
      intro tail
      rfl) suffix3997
  | decide +kernel

theorem ok_root_5_11_8_b2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.r suffix3997 = some suffix3998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.l.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.l T4_11.r.r T5_8.l.r ([986656367024097810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3998
  | decide +kernel

theorem ok_root_5_11_8_b2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.l suffix3998 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.l ([1621304086023604498] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_5_11_8_b2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.r suffix3999 = some suffix4000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.l T5_8.l.r ([896285904313556078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4000
  | decide +kernel

theorem ok_root_5_11_8_b2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.l suffix4000 = some suffix4001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4001
  | decide +kernel

theorem ok_root_5_11_8_b2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.r suffix4001 = some suffix4002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_5.l.r.v).add T4_11.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_0.l.r T3_5.l.r T4_11.r.r T5_8.l.r ([1351087443030649514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4002
  | decide +kernel

theorem ok_root_5_11_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_0.l T3_5.l T4_11.r T5_8.l suffix3680 = some suffix4002 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.l T2_0.l T3_5.l T4_11.r T5_8.l suffix3681 = some suffix4002
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3988)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3803)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3776)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3743)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3710)
            · exact ok_root_5_11_8_b2_b0
            · exact ok_root_5_11_8_b2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3753)
            · exact ok_root_5_11_8_b2_b2
            · exact ok_root_5_11_8_b2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3801)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3777)
            · exact ok_root_5_11_8_b2_b4
            · exact ok_root_5_11_8_b2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3802)
            · exact ok_root_5_11_8_b2_b6
            · exact ok_root_5_11_8_b2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3927)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3863)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3830)
            · exact ok_root_5_11_8_b2_b8
            · exact ok_root_5_11_8_b2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3894)
            · exact ok_root_5_11_8_b2_b10
            · exact ok_root_5_11_8_b2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3960)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3928)
            · exact ok_root_5_11_8_b2_b12
            · exact ok_root_5_11_8_b2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3961)
            · exact ok_root_5_11_8_b2_b14
            · exact ok_root_5_11_8_b2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3994)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3992)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3990)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3989)
            · exact ok_root_5_11_8_b2_b16
            · exact ok_root_5_11_8_b2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3991)
            · exact ok_root_5_11_8_b2_b18
            · exact ok_root_5_11_8_b2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3994)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3993)
            · exact ok_root_5_11_8_b2_b20
            · exact ok_root_5_11_8_b2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3994)
            · exact ok_root_5_11_8_b2_b22
            · exact ok_root_5_11_8_b2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3998)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3996)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3995)
            · exact ok_root_5_11_8_b2_b24
            · exact ok_root_5_11_8_b2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3997)
            · exact ok_root_5_11_8_b2_b26
            · exact ok_root_5_11_8_b2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4000)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3999)
            · exact ok_root_5_11_8_b2_b28
            · exact ok_root_5_11_8_b2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4001)
            · exact ok_root_5_11_8_b2_b30
            · exact ok_root_5_11_8_b2_b31

theorem ok_root_5_11_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.l T4_11.r T5_8.r suffix4002 = some suffix4189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.l T4_11.r T5_8.r ([0, 0, 1, 1, 1, 1, 1, 1, 1, 6080071044951958, 1, 95654620832845822, 1, 41621037406941182, 1, 257265633301467134, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 76919741827665806, 1, 1, 1112668001659514262, 1, 0, 1, 1, 1, 1, 1, 1, 17, 1, 212283195210530814, 1, 563158950822162294, 1, 446092435983720390, 1, 869201707334381278, 1, 1, 1, 17, 1, 17, 1, 17, 1, 1, 391908090650808086, 1, 1, 1, 17, 1, 1, 1522223395462679854, 1, 0, 6458870038699590, 1, 6071498642247342, 1, 6098548337245854, 1, 77698419397664486, 1, 6723148007849342, 21, 6450211627711910, 6573099072814574, 6459548927958462, 6555962203168246, 6116278213697014, 6309448428215870, 6177558287740358, 21, 5825482873744918, 1, 5852352188661270, 1, 5425535795719798, 1, 21, 6177661559733582, 21, 6195657514179942, 21, 5870047655075222, 6098462421433814, 6027810419039926, 0, 140717263351844534, 5947752145612606, 9, 9, 473667337205509670, 131692592169905990, 9, 9, 6054044138278358, 9, 9, 9, 303001640557763950, 5974905070755470, 9, 9, 5363396243009134, 1, 9, 302337346556669438, 1, 635313147265043822, 9, 5825594727329134, 21, 9, 9, 158644740312599910, 5790393192009238, 9, 9, 501124367343938854, 0, 32698268920356614, 1, 392647202982100590, 1, 320634143459483310, 1, 635551526538632758, 1, 186339853187685798, 6301099044888134, 267035000304844214, 6001834515144358, 456318422184107350, 6002242536619694, 500954059004640654, 203905303245561478, 5478776184667782, 1, 248338638298930750, 1, 203355826604793462, 1, 473281279774588446, 1, 5905614295571902, 6098797462068710, 140701157223366054, 5817185214332470, 131742667192319454, 5826290553044550, 365652547547422094, 113644246238035542, 347795941841403686, 1207464423871994926, 815914889973308814, 4545952121229302, 1, 824165522116242782, 869202024826515078, 1, 1351086884358040774, 1, 5373120048266662, 21, 635691980559920074, 1, 509380600156380638, 1, 986577116287126598, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4189
  | decide +kernel

theorem ok_root_5_11_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.l T3_5.r T4_11.l T5_8.l suffix4189 = some suffix4193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.l T3_5.r T4_11.l T5_8.l ([0, 1757221639533617150, 1882512674546957926, 1541101223535451390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4193
  | decide +kernel

theorem ok_root_5_11_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.r T4_11.l T5_8.r suffix4193 = some suffix4210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.r T4_11.l T5_8.r ([0, 1041465220302274558, 1, 1139691033127895038, 1, 1423145238276955918, 1, 744619286428917526, 1, 933202985956155046, 1, 1171542008460746350, 1, 806152080729317270, 1, 257012423494598654, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4210
  | decide +kernel

theorem ok_root_5_11_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_0.l T3_5.r T4_11.r T5_8.l suffix4210 = some suffix4215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_0.l T3_5.r T4_11.r T5_8.l ([0, 2053648863827553310, 1639318321675566190, 1909533788066544306, 1360094972795984982] ++ tail) = some tail from by
      intro tail
      rfl) suffix4215
  | decide +kernel

theorem ok_root_5_11_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.r T4_11.r T5_8.r suffix4215 = some suffix4238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.l T3_5.r T4_11.r T5_8.r ([0, 1495202347202108966, 1, 17, 1, 17, 1, 1103715077904891414, 680657925915885334, 1432240025479494814, 1058696128357014990, 1333073332299595270, 1, 17, 1243000880199638486, 17, 1, 860318413657595382, 1, 1252008139525524622, 914440340231957902, 1, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4238
  | decide +kernel

theorem ok_root_5_11_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.l T4_11.l T5_8.l suffix4238 = some suffix4241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.l T4_11.l T5_8.l ([0, 889376460844833610, 1307912133182233402] ++ tail) = some tail from by
      intro tail
      rfl) suffix4241
  | decide +kernel

theorem ok_root_5_11_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.l T4_11.l T5_8.r suffix4241 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.l T4_11.l T5_8.r ([8096457564318174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_5_11_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.l T4_11.r T5_8.l suffix4242 = some suffix4349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.l T4_11.r T5_8.l ([0, 0, 1461729952721278834, 1, 1506379187638769154, 1929471347822433634, 1506739578076141210, 789673648943445954, 0, 844666126062328306, 322204357137275858, 709232776716491162, 69738887034969118, 5, 5, 1141340949419399402, 528877453578345314, 916714941304543538, 412302755202341674, 5, 5, 258784964735146754, 6609404531252302, 123246019289955018, 6327809471855662, 150522471555013678, 492286273835268674, 96127398214523958, 339858571401370178, 21, 276676037704686466, 0, 1, 1658727639705564126, 1, 2063439547560510246, 1, 2198974876743013262, 1, 2522472818794512950, 1, 1524314524717421722, 1, 1784845737990525686, 1, 1, 1, 2009502634956939942, 1077336376615974570, 2269972301348643158, 1450677267814983130, 1468868301148583426, 1, 1801685608974148922, 888717630771590810, 1, 1244030980861240722, 1622096078386918618, 0, 771728854841989322, 222456340738980770, 1672439138115707954, 9, 1190264827902416914, 582471868267969298, 1568069710540490530, 9, 736219267644528770, 105758939651513154, 978894343212013426, 9, 1199879008787896282, 600943895366343298, 1370452690383386290, 9, 483120203741026786, 59983783835491314, 833991574098946306, 374887977070144314, 825143284338407778, 375007235426368394, 1148997476453443730, 671888264123280090, 330429117025802666, 6319073642576786, 654274521637787834, 9, 681490157433698594, 249293740240509762, 987325587352508466, 519157590694566530, 1919689800986662602, 1271302897799273074, 2063386702282454346, 1496091148195436778, 889279712998725986, 1523900301228078070, 1015019643851208610, 1379503492146051098, 465140903704140458, 1279821793742841362, 870196258618460426, 888131908901690138, 1648774001458415314, 1207623303302207898, 771543788996769906, 1122551971242031322] ++ tail) = some tail from by
      intro tail
      rfl) suffix4349
  | decide +kernel

theorem ok_root_5_11_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.l T4_11.r T5_8.r suffix4349 = some suffix4372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.l T4_11.r T5_8.r ([0, 348504370926836790, 21, 726507320276589210, 357361478255164438, 753459068961561734, 330234859949768150, 1059400082086574874, 672235460689017990, 600741057122679274, 5, 951731720196299346, 573517166398520274, 150038201376570414, 546108403103156930, 21, 528019620054326414, 21, 870037860224211778, 554952866046786646, 21, 780383810944121490, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4372
  | decide +kernel

theorem ok_root_5_11_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.r T4_11.l T5_8.l suffix4372 = some suffix4372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.r T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4372
  | decide +kernel

theorem ok_root_5_11_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.r T4_11.l T5_8.r suffix4372 = some suffix4373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.l.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.r T4_11.l T5_8.r ([1190651214996446686] ++ tail) = some tail from by
      intro tail
      rfl) suffix4373
  | decide +kernel

theorem ok_root_5_11_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.r T4_11.r T5_8.l suffix4373 = some suffix4378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.l.v) T1_9.l T2_0.r T3_5.r T4_11.r T5_8.l ([0, 1586268998557768426, 1720884243204684234, 5, 1450483513249569370] ++ tail) = some tail from by
      intro tail
      rfl) suffix4378
  | decide +kernel

theorem ok_root_5_11_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.r T4_11.r T5_8.r suffix4378 = some suffix4397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.r.v).add T3_5.r.v).add T4_11.r.v).add T5_8.r.v) T1_9.l T2_0.r T3_5.r T4_11.r T5_8.r ([0, 1122486008974154894, 654177511160159726, 1297721598228781986, 924089791715695854, 5, 5, 1468515469584874526, 1121914086993820974, 5, 5, 5, 806926214911778022, 473826826519936446, 1103899697074650058, 788823516170124486, 986691731783834886, 1023310000179075866, 708163489185086502] ++ tail) = some tail from by
      intro tail
      rfl) suffix4397
  | decide +kernel

theorem ok_root_5_11_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.r T2_0.l T3_5.l T4_11.l T5_8.l suffix4397 = some suffix4398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.l.v) T1_9.r T2_0.l T3_5.l T4_11.l T5_8.l ([599453221351665662] ++ tail) = some tail from by
      intro tail
      rfl) suffix4398
  | decide +kernel

theorem ok_root_5_11_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.r T2_0.l T3_5.l T4_11.l T5_8.r suffix4398 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.l.v).add T5_8.r.v) T1_9.r T2_0.l T3_5.l T4_11.l T5_8.r ([347875590169636862] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_5_11_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.r T2_0.l T3_5.l T4_11.r T5_8.l suffix4399 = some suffix4400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.l.v) T1_9.r T2_0.l T3_5.l T4_11.r T5_8.l ([1378109125491133478] ++ tail) = some tail from by
      intro tail
      rfl) suffix4400
  | decide +kernel

theorem ok_root_5_11_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.r T2_0.l T3_5.l T4_11.r T5_8.r suffix4400 = some suffix4401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_5.l.v).add T4_11.r.v).add T5_8.r.v) T1_9.r T2_0.l T3_5.l T4_11.r T5_8.r ([653029423017365342] ++ tail) = some tail from by
      intro tail
      rfl) suffix4401
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_00
