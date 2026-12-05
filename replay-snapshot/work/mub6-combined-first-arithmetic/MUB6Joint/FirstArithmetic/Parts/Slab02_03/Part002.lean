import MUB6Joint.FirstArithmetic.Parts.Slab02_03.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_6_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_4.r T4_6.r T5_8.l suffix2090 = some suffix2334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_4.r T4_6.r T5_8.l ([0, 1624535430842837594, 0, 1984392435424401706, 2686874726558102938, 9, 2849145110761116954, 1551572337440504162, 2289828493615166746, 9, 2587382702499681378, 9, 2731655722033329850, 9, 1776567618035259858, 2451711849624548954, 2668227602056492490, 1930903153237756386, 563, 2201128004282345706, 3111035277119751306, 563, 563, 1759415064842848530, 2741173438280749966, 2101740974994213450, 563, 9, 3092638386002609682, 1641890534692580050, 563, 1975323998525565362, 2830849666771424642, 2705562283881047330, 448656986736778138, 0, 861792193042356722, 1793667674589361578, 13, 13, 13, 1991513968388077210, 13, 285806507071159154, 563, 1051761250833537434, 1992530140235559686, 13, 761591973374064242, 13, 880000114187557850, 595, 13, 2298396734226371874, 13, 1148523455063078834, 2263748949581066926, 9, 0, 9, 9, 2541607911721375602, 9, 2948074605772621794, 9, 1866833047319227170, 595, 9, 2848565015297877754, 9, 9, 2694870942050506970, 9, 9, 1443319185687522406, 0, 2162360603132295058, 1298623695990889494, 2072192231359182906, 2478329467059451642, 1540239762352830674, 1595720456599489582, 2297328026103896426, 2568269380772403266, 1837477174416112034, 2965457150167959098, 1220121902955834526, 0, 1877963377756408682, 563, 2256037288555211194, 3454258234643047530, 563, 563, 1589214856750369346, 563, 2120586243516206018, 563, 2390705627344013898, 3638694944557565386, 563, 563, 1912981543200983778, 563, 2112185314533235546, 3129998302893463338, 17, 3346171432513885682, 1265509031398210766, 563, 1742890832044563194, 563, 2265307838895750278, 3382199984744454202, 2544531273180535602, 3575855141972702954, 1427638875165302470, 563, 1941049455646620806, 563, 1913570915792923082, 3084964379239998438, 7889241687829798, 0, 563, 563, 440221748276161386, 563, 6424770093059086, 567, 6715418528639842, 595, 595, 563, 1088221090769234950, 563, 6020587497975214, 595, 595, 8407426014142070, 563, 333265050637344030, 563, 7101618954210550, 567, 7488960135105638, 599, 359345475327336446, 563, 495333600686850046, 563, 6820525969215174, 587, 7243193088249502, 595, 630222116378487482, 0, 13, 2678682476207620102, 13, 2966292847724495670, 1134905861249841802, 2760705035918275134, 1228418369289486814, 1382551488710515878, 3292007191459926998, 3792029998014329294, 1912195853939668322, 2057052664911727966, 0, 2264253002646711266, 579, 9, 3453396698059941746, 603, 587, 2110757356888386378, 595, 9, 3236682939045587346, 9, 1966184814925147358, 603, 9, 3110081536681207978, 2409423198174608894, 3647912486742776226, 5, 3810042476648445986, 1679480097440276478, 587, 2147960208985923038, 587, 2480997247338020406, 3963164597187476354, 5, 4017137896124881322, 1931092552787329022, 587, 2300414187736579478, 3935616539218188930, 3674082863735478098, 988975099993178110, 0, 862302417975439062, 587, 1515684754649934934, 595, 212751098344582926, 595, 595, 1343888390682291830, 595, 1803633578515565686, 2739731802442041666, 671845581201026910, 1648326196614245162, 2054169192171121106, 944255012111523838, 587, 1183548749012910078, 587, 276667333648396286, 587, 394148406618898430, 595, 1317614075014684670, 587, 1624281336280530846, 603, 753732260277202942, 603, 943200455495839742, 603, 0, 3010800906618037778, 2974437703445424098, 1841135738294050054, 3521004985804396210, 4151984171113296946, 2227267507374347738, 5, 3610448280384985394, 2550704245453011402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2334
  | decide +kernel

theorem ok_root_4_6_8_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.l suffix2335 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.l ([0, 3753981299211939846, 1, 1, 3334329038847037446, 1, 1, 1, 3969864015902929062, 1, 4024224008051109998, 3464599365161578790, 1, 3735193694668558342, 3970725269725995014, 1, 1, 1, 563, 1, 1, 1, 4393861487210426374, 4105120844570296326, 4331013677209608198, 1, 595, 3843340724131856390, 3897824246896930822, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_4_6_8_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.r suffix2365 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_4_6_8_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.l suffix2366 = some suffix2367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.l ([3556298300249079814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2367
  | decide +kernel

theorem ok_root_4_6_8_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.r suffix2367 = some suffix2368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2368
  | decide +kernel

theorem ok_root_4_6_8_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.l suffix2368 = some suffix2393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.l ([0, 2793163056933236998, 1, 1, 2270156493007352414, 2936944152136380950, 1, 3234542452891185366, 2440959173140132678, 595, 1, 1, 1, 2224874404343443534, 1, 1, 1, 3279200132158713862, 3581499039607103494, 3442037700766904326, 1, 2449966372931367582, 3269963904871280646, 2891433828792791046, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2393
  | decide +kernel

theorem ok_root_4_6_8_b7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.r suffix2393 = some suffix2394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2394
  | decide +kernel

theorem ok_root_4_6_8_b7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.l suffix2394 = some suffix2395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.l ([3208721157744812038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2395
  | decide +kernel

theorem ok_root_4_6_8_b7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.r suffix2395 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_4_6_8_b7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.l suffix2396 = some suffix2411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.l ([0, 3843490684723925686, 3500351222387307166, 3923715521584336902, 4609682665484177702, 21, 4510911577271193878, 4365152181880131590, 4077193799039606790, 4338781537663668230, 4050515351688757254, 21, 4445702682266563086, 21, 4212364225818382942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2411
  | decide +kernel

theorem ok_root_4_6_8_b7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.r suffix2411 = some suffix2412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.r ([4131421686885613574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2412
  | decide +kernel

theorem ok_root_4_6_8_b7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.l suffix2412 = some suffix2413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.l ([4456640439539933190] ++ tail) = some tail from by
      intro tail
      rfl) suffix2413
  | decide +kernel

theorem ok_root_4_6_8_b7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.r suffix2413 = some suffix2413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2413
  | decide +kernel

theorem ok_root_4_6_8_b7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.l suffix2413 = some suffix2431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.l ([0, 3044749188207211342, 3688781111443042310, 3490297877391839598, 3806217440689491974, 3842194460196483078, 3824702447028232198, 2585074275592819834, 3368700203479855350, 2981391411724284526, 3571731660979523590, 3386714999785903114, 4093814781360091142, 4039772644638192006, 4085440883253776390, 2657131800684631522, 17, 2990398490484855922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2431
  | decide +kernel

theorem ok_root_4_6_8_b7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.r suffix2431 = some suffix2432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.r ([3941351929936257030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2432
  | decide +kernel

theorem ok_root_4_6_8_b7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.l suffix2432 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.l ([4050059281585029126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_4_6_8_b7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.r suffix2433 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.l T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_4_6_8_b7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.l suffix2433 = some suffix2466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.l ([0, 4304734178468782086, 4105674492353634310, 4223608280273821702, 1, 563, 3807935943556546566, 563, 1, 579, 4339729774413774854, 4610873979012227134, 1, 563, 4041903316284784646, 563, 1, 4521609893178200342, 4394388100253605894, 4611664808419954710, 1, 563, 4051596010224664582, 4088535374036357126, 1, 4611365500914905718, 4610446576032141382, 4611339627512066478, 4538424539638513670, 563, 4339650516088913926, 563, 4249684402597273606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2466
  | decide +kernel

theorem ok_root_4_6_8_b7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.r suffix2466 = some suffix2467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.l T5_8.r.r ([3753901758911225862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2467
  | decide +kernel

theorem ok_root_4_6_8_b7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.l suffix2467 = some suffix2468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.l ([3727681231661907974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2468
  | decide +kernel

theorem ok_root_4_6_8_b7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.r suffix2468 = some suffix2469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.l T4_6.r.r T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2469
  | decide +kernel

theorem ok_root_4_6_8_b7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.l suffix2469 = some suffix2502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.l ([0, 563, 3501146215043866630, 563, 1, 567, 3135704189836525574, 595, 1, 563, 3735008086245777414, 563, 1, 595, 3369420994273386502, 595, 1, 563, 3690745545541312518, 563, 1, 567, 3262244372424212486, 599, 1, 563, 3978694558477541382, 563, 3942903470190166022, 567, 3491541105765908590, 595, 3599988247810981894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2502
  | decide +kernel

theorem ok_root_4_6_8_b7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.r suffix2502 = some suffix2503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.l T5_8.r.r ([3474080997851308038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2503
  | decide +kernel

theorem ok_root_4_6_8_b7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.l suffix2503 = some suffix2525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.l ([0, 1, 1, 3717733219603619846, 1, 1, 3225953086521073670, 1, 1, 1, 1, 1, 1, 1, 3057130041911476230, 1, 1, 1, 3564998702836047878, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2525
  | decide +kernel

theorem ok_root_4_6_8_b7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.r suffix2525 = some suffix2526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.l T3_4.r.r T4_6.r.r T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2526
  | decide +kernel

theorem ok_root_4_6_8_b7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.l suffix2526 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.l ([0, 4610385658368647806, 4609761094022422550, 4610566338654429662, 21, 579, 4311829134392262662, 595, 4249051615675375622, 4610016479585379346, 21, 579, 4608671039980036134, 4609340211173007966, 21, 4611013948798915566, 4610226845236887878, 4611067175850668830, 4610332711529332934, 579, 4609629093641609278, 587, 4537756526308384774, 4610679945835533642, 21, 4610812294808319090, 579, 4609321427610526062, 603, 4609576771574259950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_4_6_8_b7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.r suffix2556 = some suffix2557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.l T5_8.r.r ([4455970831328641030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2557
  | decide +kernel

theorem ok_root_4_6_8_b7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.l suffix2557 = some suffix2558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.l ([4610052850277355774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2558
  | decide +kernel

theorem ok_root_4_6_8_b7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.r suffix2558 = some suffix2559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.l T4_6.r.r T5_8.r.r ([4132063948115025926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2559
  | decide +kernel

theorem ok_root_4_6_8_b7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.l suffix2559 = some suffix2592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.l ([0, 587, 4004788846194900998, 595, 3987201152262602758, 595, 3652514744166350854, 595, 3689185612518645766, 595, 4337457341846200326, 4607727318157885694, 4284003544193163270, 2765218183729718786, 3544340451885122086, 3233592965438555162, 4003778210044706822, 587, 4311565261394345990, 587, 4239859716640276486, 587, 3716250728085864694, 595, 3905793441217937414, 587, 4608314859687428214, 603, 4599760847623159814, 603, 4003812893225623910, 595, 4283476003203276806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2592
  | decide +kernel

theorem ok_root_4_6_8_b7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.r suffix2592 = some suffix2593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.l T5_8.r.r ([4166822019990904838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2593
  | decide +kernel

theorem ok_root_4_6_8_b7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.l suffix2593 = some suffix2618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.l ([0, 4149718525799636998, 1, 3626118719566708742, 1, 4608558419684090006, 4239385404935307270, 3778757578984243694, 4004411455308316678, 4546835244624089094, 4177055766648619014, 4456974417994428422, 1, 595, 3897199700790059014, 3987694742427369478, 1, 4609472488761250326, 4501042432583245830, 4609806791441609094, 4420241624816599046, 4418743716266455366, 4230017747273670662, 4608638023835291702, 4194411153723047942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2618
  | decide +kernel

theorem ok_root_4_6_8_b7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.r suffix2618 = some suffix2619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_2.l.r T2_3.l.r T3_4.r.r T4_6.r.r T5_8.r.r ([3942271096158797830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2619
  | decide +kernel

theorem ok_root_4_6_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_4.r T4_6.r T5_8.r suffix2334 = some suffix2619 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.l T2_3.l T3_4.r T4_6.r T5_8.r suffix2335 = some suffix2619
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2433)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2396)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2368)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2366)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2365)
            · exact ok_root_4_6_8_b7_b0
            · exact ok_root_4_6_8_b7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2367)
            · exact ok_root_4_6_8_b7_b2
            · exact ok_root_4_6_8_b7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2394)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2393)
            · exact ok_root_4_6_8_b7_b4
            · exact ok_root_4_6_8_b7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2395)
            · exact ok_root_4_6_8_b7_b6
            · exact ok_root_4_6_8_b7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2413)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2412)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2411)
            · exact ok_root_4_6_8_b7_b8
            · exact ok_root_4_6_8_b7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2413)
            · exact ok_root_4_6_8_b7_b10
            · exact ok_root_4_6_8_b7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2431)
            · exact ok_root_4_6_8_b7_b12
            · exact ok_root_4_6_8_b7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2433)
            · exact ok_root_4_6_8_b7_b14
            · exact ok_root_4_6_8_b7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2526)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2469)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2467)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2466)
            · exact ok_root_4_6_8_b7_b16
            · exact ok_root_4_6_8_b7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2468)
            · exact ok_root_4_6_8_b7_b18
            · exact ok_root_4_6_8_b7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2503)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2502)
            · exact ok_root_4_6_8_b7_b20
            · exact ok_root_4_6_8_b7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2525)
            · exact ok_root_4_6_8_b7_b22
            · exact ok_root_4_6_8_b7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2559)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2557)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2556)
            · exact ok_root_4_6_8_b7_b24
            · exact ok_root_4_6_8_b7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2558)
            · exact ok_root_4_6_8_b7_b26
            · exact ok_root_4_6_8_b7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2593)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2592)
            · exact ok_root_4_6_8_b7_b28
            · exact ok_root_4_6_8_b7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2618)
            · exact ok_root_4_6_8_b7_b30
            · exact ok_root_4_6_8_b7_b31

theorem ok_root_4_6_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.l T4_6.l T5_8.l suffix2619 = some suffix2627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.l T4_6.l T5_8.l ([0, 1, 2884266359715470950, 2947792495140653962, 1, 3019866217543553022, 2525078635591626318, 3425674719978630782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2627
  | decide +kernel

theorem ok_root_4_6_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.l T4_6.l T5_8.r suffix2627 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.l T4_6.l T5_8.r ([0, 4040907547056372830, 21, 3600425597985483838, 4609654366698154770] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_4_6_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.l T4_6.r T5_8.l suffix2632 = some suffix2633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.l T4_6.r T5_8.l ([4267515067640432926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2633
  | decide +kernel

theorem ok_root_4_6_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.l T4_6.r T5_8.r suffix2633 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.l T4_6.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_4_6_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.r T4_6.l T5_8.l suffix2634 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.r T4_6.l T5_8.l ([0, 1, 2639309321584893950, 2181820708947504510, 3018592995200724230, 17, 2540037909254679646, 1, 0, 1, 1, 1, 2694631730004512766, 1, 17, 1, 1972592435006205950, 17, 1, 1, 1, 1, 1, 1, 1, 1, 2200177983595417598, 0, 1984093033253334710, 2956447867854130598, 2218465052089093374, 3037908803160230762, 1, 4084771343975767910, 1830531519876468310, 4607611846908300666, 2857052300171291918, 1, 2513174394997628750, 2712331066440141974, 1, 3245767925441462270, 2282293480196861878, 3764284736093609774, 1, 591, 1822157261872746494, 591, 1, 3173095063833538558, 1, 3317553737254858214, 1, 1, 1, 2992107967925800958, 1, 2116698862647775046, 1685721630700204030, 0, 1, 1828469254222581046, 1226077970471768062, 2089678495648746830, 17, 17, 788384837590880254, 1729390423315106778, 17, 2260815152430279998, 1, 2909556194351173630, 1352956626764877822, 603, 1, 1333073365096255078, 924345472650825726, 1495203337834204822, 1, 1, 1, 2279225135197540350, 1, 17, 1, 1792440783964204582, 1, 3500394249375428606, 17, 3017419225369407150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_4_6_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.r T4_6.l T5_8.r suffix2724 = some suffix2775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.r T4_6.l T5_8.r ([0, 3404727444814437074, 4327965943099570346, 17, 4012712283059604974, 0, 4608529291732019162, 21, 4589173940313873382, 4544138237843251886, 4607870641199086026, 21, 17, 21, 4609707067619268930, 21, 4610077147083536322, 591, 4608111505971700726, 591, 4608600036422812462, 21, 4391015566401784730, 21, 4608050785666066866, 4607953574840468698, 2891317672649894682, 0, 17, 17, 3143520083958671226, 3850584771095257950, 17, 17, 591, 3922650475326399706, 591, 4598190591230476966, 17, 17, 2603088189868067114, 3359692489762825530, 17, 17, 3431750219977075154, 4138814855620404442, 17, 3940656592492971386, 3760511326068190718, 4607276609045015814, 3413735658334153426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2775
  | decide +kernel

theorem ok_root_4_6_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.r T4_6.r T5_8.l suffix2775 = some suffix2819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_4.r T4_6.r T5_8.l ([0, 3100511224264575546, 3242653102501145538, 2542865271984901534, 0, 3074157682893294106, 9, 2893249073360808642, 9, 2489441685618396574, 3638087825159584774, 3574976184142998106, 2101688473312472894, 603, 9, 3484372689392450354, 2200371866698894950, 3154791862763973974, 3709324272990169562, 2091591473661034494, 0, 1658937942789688846, 2486523216687418406, 2748562882267941434, 13, 1927549192879344554, 13, 2549590954548685886, 1569446295239864318, 603, 1903046996081733350, 3163457255635590422, 1095724373871325182, 1774479823235886758, 13, 2252529886202875094, 1749282476898447358, 2738935790474407934, 2973989102700391654, 2026628419224735358, 2387338807396068790, 3978310142461500002, 3690280388000026006, 3805549936578772814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2819
  | decide +kernel

theorem ok_root_4_6_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.r T4_6.r T5_8.r suffix2819 = some suffix2861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_4.r T4_6.r T5_8.r ([0, 4608210075942340050, 3805549568215762498, 0, 4608271580117255442, 21, 21, 603, 21, 4609744385348740450, 21, 4609437174785291522, 0, 3697463245509723642, 4418038572975300918, 4598183814201508766, 21, 2783232521774139210, 17, 3161535242199295514, 3814556673719829062, 3481290402897463210, 603, 4607875286528573934, 4608509646201689990, 4608407612815753574, 603, 3805549058963735446, 3607391726430627442, 4418038908807881030, 4174844608801867978, 21, 4607823748657440578, 2945362031342840098, 17, 3404729588001753146, 4048743730132149198, 4607286627034808918, 4608123040461927514, 4608016942862684358, 21, 4039736513033963954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2861
  | decide +kernel

theorem ok_root_4_6_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.l T4_6.l T5_8.l suffix2861 = some suffix2869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.l T4_6.l T5_8.l ([0, 13, 1877997674498826166, 2913807069809220838, 1, 2831559107466174246, 5, 3300316742668000718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2869
  | decide +kernel

theorem ok_root_4_6_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.l T4_6.l T5_8.r suffix2869 = some suffix2870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.l T4_6.l T5_8.r ([3480244580213077926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2870
  | decide +kernel

theorem ok_root_4_6_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.l T4_6.r T5_8.l suffix2870 = some suffix2873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.l T4_6.r T5_8.l ([0, 3210949034529266066, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2873
  | decide +kernel

theorem ok_root_4_6_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.l T4_6.r T5_8.r suffix2873 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.l T4_6.r T5_8.r ([4255897805917029510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_4_6_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.r T4_6.l T5_8.l suffix2874 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.r T4_6.l T5_8.l ([0, 791509037145120766, 1444578138721001470, 999277607314792358, 0, 1859745559489813798, 2625163579011111482, 17, 2841477304507439410, 1219918152746409470, 2093378570033306306, 1481294228389633286, 2363761879316175250, 2012639454350548334, 2724005508015987378, 5, 2931312034244991434, 1471829692511165998, 2264216563336878890, 1715191361054973262, 2507569457291860514, 2399293830223370930, 5, 5, 21, 231937051548114806, 7672901763637062, 0, 251257711931432862, 1291267713997478858, 593742552704753246, 1642764186452761170, 493322095393496174, 21, 628738076319128442, 701261664548298630, 1615166547666410526, 1016711696250576494, 1921622600040061666, 25009864128749566, 691146450800885118, 52330692083843070, 1015687244733750342, 2021031284679121450, 1993679902120876866, 5, 2182936768259562106, 1416841296051444790, 5, 1660176524885629762, 1, 2344441106034360318, 1939751698306178870, 0, 2102579638394953230, 2804912108855106386, 5, 3003211444385749618, 1615733945918299822, 2381077241640524738, 1859095623035264470, 2615440532804999882, 1, 2885862604209658934, 5, 3093195561591905106, 1, 2461922261234359454, 5, 2705319157057985450, 5, 5, 5, 5, 5, 1, 13, 5, 5, 1, 5, 5, 5, 1, 1541719651900202950, 1254501572507868974, 0, 953173178518085598, 1813017291093187750, 1246118389034786526, 587, 421036506049052670, 960975649265163862, 511363748276117502, 1344098396805274846, 1, 1920778432648584582, 1371973085271433142, 587, 1, 1158703273167822638, 853329585239285758, 1541869983968009670, 5, 2101581738273676178, 5, 5, 5, 1614771152834534510, 5, 1840100762072390554, 1, 5, 5, 5, 1, 1731636199195417822, 5, 5, 1948354287478250138, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_4_6_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.r T4_6.l T5_8.r suffix2996 = some suffix3081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.r T4_6.l T5_8.r ([0, 2777005740258105858, 3452950949146924650, 3961277259407413846, 2010462779526367602, 0, 2407658941288363898, 2696118084577957386, 3326243783230501742, 2064955048245147322, 9, 2578558378645493786, 3190783993638106426, 2894047915792275146, 3452142382916269038, 2001438537841096882, 2262823332578129786, 3001246339541505146, 2705415387347949426, 9, 2795250112782145538, 3326428423873901954, 2362500280748103810, 3325575847096705766, 3460884380615097486, 0, 13, 3746093890881460010, 13, 3218473686214383722, 13, 3434831409317943114, 4051481313608520670, 3691764590502222050, 3872071595035989986, 4610358117354558498, 3326296305981987114, 3879904688757732770, 3538185626664835090, 4285448617675920442, 13, 13, 3128665872382564418, 13, 5, 3038356320949377394, 5, 3736352562077505098, 4402093598653772882, 2667236525456382818, 0, 2731399428438137050, 3307631405014160810, 587, 3591516588522165346, 2145202062584510834, 2874723406229526074, 587, 3136064203321636106, 2884134925114554826, 3424417235149190690, 587, 3753347211023873250, 2270858864201497178, 2982462497640879810, 2221561560269069002, 3261813303785862554, 2686855892829215066, 9, 2849099965886634122, 3425358167993865722, 2272050124911811074, 2479374157503011090, 3055606031209305706, 2740696906941340122, 3289915936227899226, 2902958572159637778, 3519749128106022514, 2361867202417662602, 9, 2560201610743519658, 3145440640914151154, 3689795894205076666, 3155142498691586458, 2875524013214406986] ++ tail) = some tail from by
      intro tail
      rfl) suffix3081
  | decide +kernel

theorem ok_root_4_6_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.r T4_6.r T5_8.l suffix3081 = some suffix3227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_4.r T4_6.r T5_8.l ([0, 1607352067276414150, 0, 17, 1742687904800447502, 2634153971811358810, 17, 17, 5, 3138618560465606874, 17, 5, 2750939947706882330, 5, 3003308832702076938, 17, 5, 17, 2940109857535039090, 665555066681302254, 0, 927220202800684334, 1976250658445072602, 1256211845455289330, 2318753125785147226, 7848789398593062, 899323678695627258, 35350031653412270, 1354490903443544082, 1309648136444058982, 587, 5, 587, 322837103668895526, 587, 710410682868178390, 2979, 2219295358662482242, 17, 1624543483391908346, 1876881530614192354, 5, 5, 5, 5, 5, 1885488550527375962, 5, 5, 0, 2679269991647286722, 1823164537616995850, 5, 2831970372360869666, 5, 5, 2191954060154771370, 2579514479641368074, 5, 5, 5, 0, 5, 5, 5, 5, 5, 2849799417312057818, 5, 5, 5, 5, 5, 5, 2939708836447001274, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 587, 5, 587, 736834163587424118, 587, 5, 2983, 5, 587, 5, 5, 5, 607, 5, 2308096383137085442, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 2407775144232622314, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3227
  | decide +kernel

theorem ok_root_4_6_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.r T4_6.r T5_8.r suffix3227 = some suffix3415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_4.r T4_6.r T5_8.r ([0, 0, 3899787861276234850, 17, 3593191595442181138, 4070023417570013526, 3881615708718633614, 1, 3899533023426647386, 4610837599039369654, 4124853973955908658, 4610837976627556622, 3610889617760326978, 4250026751075594702, 3863267328938480638, 4610534760945733638, 3245992567749220090, 3835836305573418050, 5, 3989038037995623254, 4105525217614106630, 3881010130837311790, 1, 0, 3056705207829492794, 3610137780011454926, 3502909145420403198, 1, 2362412637646157074, 3136741313506026086, 2722982228841214702, 1, 587, 3763066764964491870, 587, 4150587550819889270, 567, 3289626343763768070, 2987, 3618556362588213566, 2912686673487730274, 3434787476634711006, 3119962370558924106, 3673619088862884486, 2434927259153487538, 9, 2696329663231300946, 3272403275798319846, 2975499796854347554, 3547245629002634338, 3155749472345003570, 3808604035460649758, 2587829924379236210, 3164009038665381066, 2804134776552822378, 3407344250520908686, 3618521418734309486, 0, 3881449240274145294, 1, 1, 3209731825979412510, 1, 1, 3853996891230442054, 1, 4169460177277292710, 1, 3434568991404724686, 1, 3808623035808780294, 1, 17, 2957688129642828798, 1, 5, 4006876931357151742, 3029455632672494938, 3682222269133926942, 5, 1, 1, 0, 3944393260792813098, 4610644256548328086, 4151708608876254498, 4610679792747164150, 3664691122334078514, 4484064449656869414, 3890051629478581522, 4610306246967456038, 4061390171105400554, 21, 5, 3754560950506624778, 4609936660887573206, 3979943456427480578, 4610086507557122614, 5, 5, 3826662134993917178, 5, 5, 5, 5, 5, 5, 5, 4609488708717121958, 3853386120477807818, 4573654052507856902, 0, 587, 3942982171899638494, 587, 4393562148631179494, 587, 3442458614643282846, 587, 3807426235169591774, 587, 4167871993867424582, 587, 4609462406379286910, 587, 3599724133585900594, 587, 4041235381361209958, 3020342442097383362, 3637159394912769274, 5, 3790396294493639690, 2686680589326620714, 3280918031282435426, 2875972631230682946, 3537772838113055786, 5, 3663996412003095970, 5, 5, 2749520023730002130, 3397791839527441906, 5, 3591605073303573754, 3996296236599906910, 0, 3862709627196019670, 4501833480610844678, 5, 1, 3492746539195962326, 4185939873209233414, 3835292952649798214, 1, 3925513920009213194, 4609691336248127734, 5, 4609858642026844286, 3573486082836141394, 4608891450707546118, 5, 4501148192574181382, 5, 5, 5, 5, 5, 3772109681065988862, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4275766116401328134, 2812904807612814970, 2975087462696621330, 3555884594941202846, 5, 5, 3001721860309129202, 3492429364803409274, 5, 3537553622545994834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3415
  | decide +kernel

theorem ok_root_4_6_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.l T4_6.l T5_8.l suffix3415 = some suffix3416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.l T4_6.l T5_8.l ([3790861187269951486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3416
  | decide +kernel

theorem ok_root_4_6_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.l T4_6.l T5_8.r suffix3416 = some suffix3417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.l T4_6.l T5_8.r ([4059845537196203854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3417
  | decide +kernel

theorem ok_root_4_6_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.l T4_6.r T5_8.l suffix3417 = some suffix3418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.l T4_6.r T5_8.l ([4611515907661900658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3418
  | decide +kernel

theorem ok_root_4_6_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.l T4_6.r T5_8.r suffix3418 = some suffix3419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.l T4_6.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3419
  | decide +kernel

theorem ok_root_4_6_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.r T4_6.l T5_8.l suffix3419 = some suffix3499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.r T4_6.l T5_8.l ([0, 1, 2776188857539231742, 1, 0, 1, 3011892981696306590, 5, 3237275573424233630, 1, 2542740858109697534, 1, 2804204954703633638, 1, 1, 1, 3485008650597048046, 1, 1, 1, 2948073971838361358, 5, 5, 5, 1, 1, 1, 5, 1, 1, 5, 1, 2279751601570865150, 1, 0, 1, 1992414020140801774, 1, 2298993209109388718, 1, 1324866117176565758, 1, 1640448098834587430, 1, 1, 1, 2379556908114649046, 1, 1, 1, 1766078524596502526, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 3460587076297367550, 1, 1, 3081269653054431062, 1, 5, 1, 1, 5, 1, 3127848384325492102, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3499
  | decide +kernel

theorem ok_root_4_6_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.r T4_6.l T5_8.r suffix3499 = some suffix3568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.r T4_6.l T5_8.r ([0, 4013973922037899118, 0, 3934809316313274842, 4115169157450832074, 21, 3501611278789515818, 4113757600666293770, 3718065806035130626, 4609391114292704402, 4294868347167832906, 21, 3834358621404142538, 4491540905387914890, 4059961171137010274, 21, 5, 3110264415665003018, 5, 3835273458481108666, 3218166062881184474, 5, 4015223895094204210, 4608678767861561066, 3260709076249615862, 0, 3027731315391732458, 3572622709559604898, 591, 3969097892341699930, 2378303398165748618, 3090082858976368474, 2756711526105619130, 3405449285180610106, 3252062671276612782, 3788201849883776834, 3536361425154874146, 4301726659692189162, 2458972572978240542, 17, 2819260792191712194, 3598409409737086706, 2803518706292890226, 3388740101461915602, 5, 3591569322037745402, 2424609888471620402, 3000894495819937874, 2631995467893840466, 3244220885812557698, 2884275704973761362, 3509994295312685154, 3046625356799810170, 3735376706945423242, 2487220641762122782, 3090557590300932330, 2694676589869800234, 3360909993284106274, 4112382347842967242, 3950426968088657918, 4455195975660609046, 3296641287163969022, 3796708469743033550, 4201865061843048746, 3299002642788784818, 3055369008221002322, 3536998867390175362, 3528422160378895438, 3253149133900356522] ++ tail) = some tail from by
      intro tail
      rfl) suffix3568
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_03
