import MUB6Joint.FirstArithmetic.Parts.Slab00_04.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_4_2 : run_root_11_4 T5_2 suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_11_4_3 : run_root_11_4 T5_3 suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_11_4_4 : run_root_11_4 T5_4 suffix1054 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_4 ([0, 7787328056368486, 1949676015661026194, 121594482432433574, 8617502847282002, 8300327424306074, 882621971229977370, 999795275723205474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_11_4_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.l T4_4.l T5_5.l suffix1063 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.l T4_4.l T5_5.l ([0, 8284920754109614, 981784585677871818, 17, 1643813190724851850, 8354623367867966, 1616104770816789410, 153120362010648142, 1986085760956971714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_11_4_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.l T4_4.l T5_5.r suffix1072 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.l T4_4.l T5_5.r ([0, 2976676506686592218, 3102142942469080906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_11_4_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.l T4_4.r T5_5.l suffix1075 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.l T4_4.r T5_5.l ([0, 5, 17, 2679639606273890450, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_11_4_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.l T4_4.r T5_5.r suffix1080 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.l T4_4.r T5_5.r ([0, 3900115550756369618, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_11_4_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.r T4_4.l T5_5.l suffix1083 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.r T4_4.l T5_5.l ([0, 9, 882701993591975838, 2706246953206598626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_11_4_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.r T4_4.l T5_5.r suffix1087 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.r T4_4.l T5_5.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_11_4_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.r T4_4.r T5_5.l suffix1089 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.l T3_11.r T4_4.r T5_5.l ([0, 4539624580499004494, 1832961111877238126, 3436242826966518386, 2679637679066561418, 4035221329099233386, 13, 3746154868228827794, 13, 3971264481460955458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_11_4_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.r T4_4.r T5_5.r suffix1099 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.l T3_11.r T4_4.r T5_5.r ([0, 4052621069089834834, 9, 4611339707267466634, 21, 4322510624923191498, 4610837458129512338, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_11_4_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.l T4_4.l T5_5.l suffix1107 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.l T4_4.l T5_5.l ([0, 7840396354226850, 8936543617468522, 17, 801640000793826890, 7839932280032186, 72047728504531706, 8283903350958978, 0, 17, 1914029090496272250, 17, 17, 495394164948376862, 2274017318735735114, 17, 2355381170986670130, 17, 1346575692494526010, 17, 17, 8636012873092058, 1553740729129904186, 17, 1751898975982749410, 17, 17, 9, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 8320259603924666, 17, 90071260148171818, 21, 8302112906242194, 7896892673247746, 0, 17, 765611452707161290, 17, 17, 21, 756603746021951146, 17, 1089869977312814418, 17, 17, 17, 17, 21, 8962322586682618, 17, 432344556833178534, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 99077920993225170, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_11_4_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.l T4_4.l T5_5.r suffix1189 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.l T4_4.l T5_5.r ([0, 13, 2319353245939040798, 2273304852382017314, 2616229300585776362, 3228147078092202958, 13, 1787901990540517382, 1607212126931215610, 1977078905301574150, 3048425442901844166, 17, 2121193964326520050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_11_4_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.l T4_4.r T5_5.l suffix1202 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.l T4_4.r T5_5.l ([0, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_11_4_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.l T4_4.r T5_5.r suffix1265 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.l T4_4.r T5_5.r ([0, 2760705589273362598, 3129999989294170766, 3800772742427656262, 3548834411784225038, 2337041550260609030, 2562546453908267134, 3192487563158323206, 3012694984598872070, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_11_4_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.r T4_4.l T5_5.l suffix1277 = some suffix1353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.r T4_4.l T5_5.l ([0, 8001955266055478, 1237775111896697778, 8652170700156334, 0, 810548350407856126, 2696686356005866106, 1044832237105737310, 2859325995727014410, 1769022550595350526, 9, 1814480416038326270, 3264015861809400602, 8582290919476966, 2192441587544648234, 27018764890770990, 2292233142622095698, 944687871727103998, 2750258230414076730, 945136094853476350, 2948834080544402178, 17, 17, 1959062492409032494, 17, 9, 17, 17, 1161925307261341534, 2823032963730524834, 1273889779811380654, 2751263970021112802, 21, 8573966330714810, 8054449086155626, 0, 21, 1247081601652566386, 8248160709061562, 1400617294230800330, 21, 2182874874311482178, 8193919190462302, 2336581699316808386, 21, 8802965598418874, 21, 432343521151477194, 21, 1291214839145822858, 21, 1300841652067236202, 17, 1580533044217891250, 17, 17, 21, 9, 162126164807044958, 2363894431438170722, 17, 720574377361762466, 17, 17, 21, 1526005221760711298, 17, 1535724569551030730, 161650205885656502, 1778706353246223074, 17, 1832962591716911842, 576335596963433226, 17, 1152919039906204050, 1887004700560984778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1353
  | decide +kernel

theorem ok_root_11_4_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.r T4_4.l T5_5.r suffix1353 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.r T4_4.l T5_5.r ([0, 0, 3574655444576110370, 9, 3466639516752930298, 9, 3664357434281576346, 9, 9, 2102123501961991994, 0, 3038568973993747930, 3282137205004911666, 3826602332148859702, 9, 3556288626821162642, 9, 2705496287413965814, 2967219714552582470, 3790714427237392662, 3092224505774831210, 3380753777290630378, 3907358755380196262, 3066228443120182714, 9, 2615710279558227346, 17, 3493727566251361046, 3137915999956485674, 3174041751567442942, 3020988530390497138, 2463018222180927194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_11_4_5_b14_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l suffix1386 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l ([792629761591872622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_11_4_5_b14_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r suffix1387 = some suffix1420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r ([0, 17, 3021912936434223362, 17, 17, 1914025543407652774, 3548217339593804482, 2085162621787458982, 3918127995056245234, 17, 1905020169346680818, 17, 17, 990681972841672598, 2779, 1310543366199766398, 2386904406225234070, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1420
  | decide +kernel

theorem ok_root_11_4_5_b14_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l suffix1420 = some suffix1421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l ([1787925099161999978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1421
  | decide +kernel

theorem ok_root_11_4_5_b14_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r suffix1421 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3494789914541041394, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_11_4_5_b14_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_11_4_5_b14_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r suffix1453 = some suffix1477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r ([0, 13, 3898930066744716194, 13, 4142445246453926690, 13, 13, 13, 3673661866899327874, 13, 3754933368771922538, 13, 13, 13, 13, 9, 17, 17, 2273838429850586814, 3484902855861938954, 17, 3818608689340795562, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1477
  | decide +kernel

theorem ok_root_11_4_5_b14_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l suffix1477 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_11_4_5_b14_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r suffix1478 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r ([0, 13, 4286833113673140770, 13, 4593491304848509154, 13, 13, 13, 13, 13, 3926351629840001346, 13, 4251033015643072442, 13, 13, 13, 13, 17, 17, 17, 17, 13, 13, 13, 17, 17, 17, 17, 17, 13, 13, 13, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_11_4_5_b14_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l suffix1511 = some suffix1512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l ([8845346241170234] ++ tail) = some tail from by
      intro tail
      rfl) suffix1512
  | decide +kernel

theorem ok_root_11_4_5_b14_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r suffix1512 = some suffix1545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r ([0, 17, 2170732019244451622, 17, 17, 8695004862312134, 2134703187886753590, 324254954063326462, 2814745992835163930, 17, 963768277751022634, 17, 17, 8000844119616498, 1499694558105745202, 8414149170260738, 1977076514418402546, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1545
  | decide +kernel

theorem ok_root_11_4_5_b14_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l suffix1545 = some suffix1546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l ([1044831272592419146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1546
  | decide +kernel

theorem ok_root_11_4_5_b14_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r suffix1546 = some suffix1578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r ([0, 17, 17, 17, 17, 17, 2976875983679538474, 17, 17, 17, 17, 17, 17, 17, 2337364918818513686, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1578
  | decide +kernel

theorem ok_root_11_4_5_b14_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l suffix1578 = some suffix1579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1579
  | decide +kernel

theorem ok_root_11_4_5_b14_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r suffix1579 = some suffix1611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r ([0, 13, 3191600785388731074, 13, 3317930273734027674, 13, 13, 13, 13, 13, 2624032883638614498, 13, 2804414363580209298, 13, 13, 13, 13, 1616145759020068462, 3255350924203985658, 17, 3629720984063765066, 13, 13, 13, 890951870374874622, 2805280777304308394, 17, 3030654273238927642, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1611
  | decide +kernel

theorem ok_root_11_4_5_b14_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l suffix1611 = some suffix1612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1612
  | decide +kernel

theorem ok_root_11_4_5_b14_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r suffix1612 = some suffix1645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r ([0, 13, 3511870930989680698, 13, 3836561112910980698, 13, 13, 13, 13, 13, 3038905009680844546, 13, 3372611186991899834, 13, 13, 13, 13, 17, 17, 17, 17, 13, 13, 13, 13, 17, 17, 17, 17, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1645
  | decide +kernel

theorem ok_root_11_4_5_b14_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l suffix1645 = some suffix1646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1646
  | decide +kernel

theorem ok_root_11_4_5_b14_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r suffix1646 = some suffix1647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1647
  | decide +kernel

theorem ok_root_11_4_5_b14_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l suffix1647 = some suffix1648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1648
  | decide +kernel

theorem ok_root_11_4_5_b14_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r suffix1648 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_11_4_5_b14_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l suffix1649 = some suffix1649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1649
  | decide +kernel

theorem ok_root_11_4_5_b14_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r suffix1649 = some suffix1650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r ([3220069580661688938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1650
  | decide +kernel

theorem ok_root_11_4_5_b14_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l suffix1650 = some suffix1651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1651
  | decide +kernel

theorem ok_root_11_4_5_b14_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r suffix1651 = some suffix1652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1652
  | decide +kernel

theorem ok_root_11_4_5_b14_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l suffix1652 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_11_4_5_b14_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r suffix1653 = some suffix1654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1654
  | decide +kernel

theorem ok_root_11_4_5_b14_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l suffix1654 = some suffix1655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1655
  | decide +kernel

theorem ok_root_11_4_5_b14_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r suffix1655 = some suffix1656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1656
  | decide +kernel

theorem ok_root_11_4_5_b14_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l suffix1656 = some suffix1657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l ([1274514337018539022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1657
  | decide +kernel

theorem ok_root_11_4_5_b14_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r suffix1657 = some suffix1658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r ([2580558545655654722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1658
  | decide +kernel

theorem ok_root_11_4_5_b14_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l suffix1658 = some suffix1659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1659
  | decide +kernel

theorem ok_root_11_4_5_b14_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r suffix1659 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_11_4_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.l T2_4.r T3_11.r T4_4.r T5_5.l suffix1385 = some suffix1660 := by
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

theorem ok_root_11_4_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.r T4_4.r T5_5.r suffix1660 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.l T2_4.r T3_11.r T4_4.r T5_5.r ([0, 0, 3845210071799416330, 4087960463728485570, 4205946711452263538, 4394464800443024214, 3988897970759362466, 4304462120078001826, 4412139939486197042, 3773293344099116122, 4124024565378835278, 4215209186383446510, 4475608913191944542, 3961876355815573154, 4177724129164199210, 4349559671823295786, 4493195988225696726, 17, 17, 9, 17, 17, 9, 17, 17, 3664924962669512538, 17, 17, 3845244955524645830, 0, 17, 17, 17, 17, 4611032367461213506, 4610483075520947210, 17, 21, 17, 4556832130958409734, 17, 17, 4611076373813863286, 4610447959977616038, 17, 4610544837570085278, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4611481062754033798, 4124651119503525746, 9, 4539122654030218730, 4610943629243606042, 0, 3647474227078316462, 4151151870878425406, 3773777387399872518, 4223345839053234182, 3907912299354932498, 4222768964480877510, 4394771555598148310, 4592319220622803446, 3102459602414493702, 3844880759855456262, 3111326013257392134, 3709755119230164998, 3800032582124925582, 4258868190373917134, 4142701969702834182, 4502282498531667974, 17, 17, 17, 17, 3565942553660655178, 9, 17, 17, 17, 17, 17, 17, 3417526110457013418, 3880873848138769302, 17, 4214417314674139606, 3755603980125716686, 0, 17, 4016136250479116294, 17, 4611234737990983878, 4610456833514520798, 17, 4538469737438625798, 17, 3908374310026821638, 4250080980098506758, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1, 17, 17, 17, 17, 17, 3854612580675436550, 3872897909187245418, 3917266583507047458, 4197077780970382326, 4611321741010071934, 3300933725648209618, 17, 9, 4503595568699860658, 9, 2922833624390993162, 3390768550102180774, 17, 17, 3408940037040719562, 3981178141160154410, 4197096527613297542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.l T4_4.l T5_5.l suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.l T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.l T4_4.l T5_5.r suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.l T4_4.r T5_5.l suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.l T4_4.r T5_5.r suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.r T4_4.l T5_5.l suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.r T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.r T4_4.l T5_5.r suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.r T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.r T4_4.r T5_5.l suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.l T3_11.r T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.r T4_4.r T5_5.r suffix1801 = some suffix1801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.l T3_11.r T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1801
  | decide +kernel

theorem ok_root_11_4_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.l T4_4.l T5_5.l suffix1801 = some suffix1802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.l T4_4.l T5_5.l ([990790114912832010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1802
  | decide +kernel

theorem ok_root_11_4_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.l T4_4.l T5_5.r suffix1802 = some suffix1802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1802
  | decide +kernel

theorem ok_root_11_4_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.l T4_4.r T5_5.l suffix1802 = some suffix1803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.l T4_4.r T5_5.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1803
  | decide +kernel

theorem ok_root_11_4_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.l T4_4.r T5_5.r suffix1803 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.l T4_4.r T5_5.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_11_4_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.r T4_4.l T5_5.l suffix1804 = some suffix1805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.r T4_4.l T5_5.l ([1373595095078988282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1805
  | decide +kernel

theorem ok_root_11_4_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.r T4_4.l T5_5.r suffix1805 = some suffix1805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.r T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1805
  | decide +kernel

theorem ok_root_11_4_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.r T4_4.r T5_5.l suffix1805 = some suffix1806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_0.r T2_4.r T3_11.r T4_4.r T5_5.l ([2364386279461677122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1806
  | decide +kernel

theorem ok_root_11_4_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.r T4_4.r T5_5.r suffix1806 = some suffix1807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_0.r T2_4.r T3_11.r T4_4.r T5_5.r ([3021912309420754338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1807
  | decide +kernel

theorem ok_root_11_4_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_11.v).add T4_4.v).add T5_5.v) T1_0 T2_4 T3_11 T4_4 T5_5 suffix1062 = some suffix1807 := by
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

theorem ok_root_11_4_6 : run_root_11_4 T5_6 suffix1807 = some suffix1810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_6 ([0, 3048758913566162950, 3274114137519632894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1810
  | decide +kernel

theorem ok_root_11_4_7 : run_root_11_4 T5_7 suffix1810 = some suffix1810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1810
  | decide +kernel

theorem ok_root_11_4_8 : run_root_11_4 T5_8 suffix1810 = some suffix1810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1810
  | decide +kernel

theorem ok_root_11_4_9 : run_root_11_4 T5_9 suffix1810 = some suffix1810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1810
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_04
