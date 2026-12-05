import MUB6Joint.FirstArithmetic.Parts.Slab00_08.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_8_6 : run_root_11_8 T5_6 suffix1992 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_11_8_7 : run_root_11_8 T5_7 suffix1992 = some suffix1996 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_7 ([0, 6644613875413550, 528903764090089478, 7004553668088914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1996
  | decide +kernel

theorem ok_root_11_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_8.l T5_8.l suffix1997 = some suffix2038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_8.l T5_8.l ([0, 130630777270882958, 654309680242131158, 1031358906333720902, 6107730103285418, 21, 5676653534925930, 5294302962362178, 13, 1217866615067557894, 1577367695516270598, 6539326752965842, 6934851419431070, 0, 520300958234837350, 519668159228420414, 13, 871581480061804654, 1069186001821753350, 889305890968846982, 1077780175587599110, 7013453447865370, 21, 21, 88121995789467966, 21, 195707524939195514, 13, 13, 1209483479115554822, 1542363042231377926, 13, 1280662413331939582, 21, 7295379463152014, 6768129444627682, 457865894767779846, 619740531792691206, 439526375882015286, 376080590704468590, 5792038056289594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2038
  | decide +kernel

theorem ok_root_11_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_8.l T5_8.r suffix2038 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_8.l T5_8.r ([0, 17, 17, 94592632419776978, 1031331867933874066, 17, 1197965204855056858, 1999870910989862210, 2458973924549046974, 17, 717066296008030338, 2550021507840437162, 0, 1441494927072068754, 3080470233306663666, 1576532547248457890, 17, 1828628298980233222, 3332671495069362226, 1810455802681165202, 17, 6002369732245402, 2315447011361594894, 5224783542889434, 2134907791278518270, 239, 2783346065833720746, 4749793908755030, 1085375612319706102, 1991681749081613054, 3616416884853172634, 13, 2334038437413847046, 3922643732908516858, 2198433916251530238, 3368701073989216562, 204548743065875490, 2667348121602485130, 789436152902207850, 2531251624674406398, 239, 239, 239, 239, 2981751319787084474, 0, 17, 653268236058327930, 17, 13, 1252880304717928802, 2612096474029129302, 2756210931429403806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_11_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_8.r T5_8.l suffix2091 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_11_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_8.r T5_8.r suffix2091 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_11_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_8.l T5_8.l suffix2091 = some suffix2172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_8.l T5_8.l ([0, 9, 1747597793032319198, 17, 9, 2234118047506976950, 17, 402670308033597926, 698988631590154902, 9, 842831424249218466, 9, 1541214005890437662, 9, 1522856929119610010, 1740248605159612422, 2108884226465824774, 2009044645750915358, 2442202976067731462, 2414420907736285294, 880491973481070598, 0, 1236363995970469894, 1569181844793589766, 1159530432776085894, 1424636133775524262, 1551598137006145542, 1884486277280817158, 9, 1712918964363124870, 619819095695179918, 700584770269130758, 628518783880905350, 709135096688648942, 1007075663668862982, 1281496036160909318, 925738535173284246, 1114467515647910302, 1533715997568335878, 1875664208069582854, 1308307747722108950, 1650062646174416902, 1, 2091854298817806342, 1614552212944551942, 1965419713410531334, 980168810066083846, 1254659697230454790, 790789305522987294, 898515297284202726, 1353888190803050502, 1650914599612768262, 1088017852908404774, 1353378455821328390, 673018789710922270, 0, 9, 1433309407912297482, 9, 1685581037961994942, 21, 762791676440241498, 9, 1114107305330058214, 1149819790891992530, 13, 1622663168689136246, 1524225451727954190, 1865936361217417518, 1856639148590424934, 808513725019964190, 952136671188820942, 1023851518245934634, 1078729470734221830, 1289941462541861454, 9, 1316637926986187922, 1542423949288890374, 1920189670372646918, 9, 1748485906368971238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2172
  | decide +kernel

theorem ok_root_11_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_8.l T5_8.r suffix2172 = some suffix2321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_8.l T5_8.r ([0, 17, 17, 1756410789997802954, 17, 1774425480731764754, 2305849386660934762, 17, 17, 2846282969104134390, 17, 17, 3098589599273971718, 17, 17, 0, 2306730103888007174, 3571361902128002410, 2143721771799585398, 17, 2541255410039541766, 3805548679486149302, 2459122755546259462, 17, 239, 239, 239, 239, 1861022161196545130, 2567581384977675942, 243, 243, 2550535906254340102, 4210873697343656510, 2495451538405613574, 3562355566344980074, 2676812171055005702, 4166188922666774534, 2658116767358181382, 3751506416115352502, 239, 239, 239, 239, 239, 239, 239, 239, 0, 17, 17, 3734167918610774978, 17, 17, 5, 17, 4409295356876958002, 17, 17, 4607374309725558498, 17, 3770601585016572514, 3671711440494554042, 3877984855566773438, 17, 4220732557277804706, 3896768113352264450, 4363995177232018178, 17, 0, 17, 17, 968405526269708354, 17, 17, 1513665823659418986, 17, 17, 2360220455711843474, 17, 2621174087834583350, 17, 17, 1423770800616363546, 2855290519361497946, 1585803630009989426, 17, 243, 243, 1792775579058730610, 17, 2981390428251122202, 0, 2685563777120923654, 3967765797941538918, 2648783481654312966, 17, 5, 2766166956337766406, 17, 2262708501538877446, 5, 2018736243733811206, 3350684507722945682, 5, 5, 2352252952371417094, 3517510744511869526, 2757982216841486342, 3824433779745173510, 2748456520951308294, 3940657235812589838, 1, 3644566545414664198, 2820680905690660870, 3841920619452182534, 2461148754891509766, 3590777972132409574, 215, 243, 2605281337626873862, 3581911227284058118, 2523812293812150278, 3770161336512425990, 3616397202617423410, 0, 17, 17, 1910193160230126438, 17, 17, 2207588627224699374, 17, 17, 2774656436299317254, 17, 17, 2838084491608915974, 17, 17, 215, 243, 2090241251589014578, 17, 2433098762620018694, 3544340005200413374, 2324586285145850510, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2321
  | decide +kernel

theorem ok_root_11_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_8.r T5_8.l suffix2321 = some suffix2325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_8.r T5_8.l ([0, 9, 1207878660583065250, 1784242196302202098] ++ tail) = some tail from by
      intro tail
      rfl) suffix2325
  | decide +kernel

theorem ok_root_11_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_8.r T5_8.r suffix2325 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_8.r T5_8.r ([0, 2026627794470291770, 2422944059394680594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_11_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_8.l T5_8.l suffix2328 = some suffix2339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_8.l T5_8.l ([0, 21, 0, 21, 21, 21, 21, 7830837130076806, 7382760505287962, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2339
  | decide +kernel

theorem ok_root_11_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_8.l T5_8.r suffix2339 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_8.l T5_8.r ([0, 21, 5957233661573722, 1703035759855926686, 5575085153659966, 21, 6793814659586874, 1947369860282387654, 0, 7144611645675914, 1316847538581110598, 21, 1361453205755875326, 6309386276092298, 694687034274479018, 5848128547707746, 4757485344354086, 5, 21, 21, 5, 21, 574175332541816830, 7488062664939530, 1839590911574670550, 6846652650318650, 1604815114574368766, 239, 239, 239, 239, 21, 971204625186799102, 853592744502317054, 8089401346848626, 1200984482388114470, 7549146293168594, 239, 0, 5, 2631283358585679870, 5, 5, 2856282839600164806, 5, 5, 2262497615246389246, 2830066041397849334, 9, 2775653779329175278, 3028180264148642870, 9, 2982713671633202774, 3271014287680007622, 9, 9, 2307762765112495958, 2587293221150366918, 5, 2469856952577584862, 9, 0, 6028599812869270, 1496029383903309822, 825920288530165758, 21, 1667601906565148670, 6196322504784866, 1748345754223972350, 239873802413022766, 1793232432259563518, 21, 21, 1006222903594528766, 1181529467526426622, 1937434965489225726, 21, 7461021232208690, 1407579023356640782, 21, 1114528852596051966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_11_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_8.r T5_8.l suffix2420 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_11_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_8.r T5_8.r suffix2420 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_8.r T5_8.r ([5676853857987982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_11_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_8.l T5_8.l suffix2421 = some suffix2537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_8.l T5_8.l ([0, 21, 6555017196000770, 6186036756137978, 591828811008013410, 627436031216256658, 21, 6844669991192762, 7356114604581478, 0, 21, 7689464423191078, 21, 7215076770038938, 413066259193659606, 385991463965118542, 394735613651681958, 394515530937795326, 21, 21, 8132795091784446, 7698019896943866, 161080639606284302, 242101254580572166, 21, 16495281460077166, 746376852392493062, 971459844541460486, 556997339200758078, 583886901080629502, 21, 8212599509635894, 21, 8326949423468686, 8475980259373190, 21, 7957693728670494, 21, 0, 21, 21, 448137046576366898, 528841638141150986, 21, 21, 151102408374117698, 303820566266984330, 574713014144320278, 619458816657703846, 21, 700145790266598866, 21, 21, 7531667415737666, 21, 511697279748476990, 0, 773310025580023822, 1007338498404454406, 9, 835824013307503054, 5, 9, 1209587323129458910, 5, 9, 169897576105210686, 638192506226733630, 1165079504392978438, 1435180892073185286, 881221096071307350, 1052190575713689606, 1759334366023225350, 9, 1497941153569259526, 674771067314335750, 377217730541773190, 341241297764503902, 5, 9, 809514233358528606, 9, 0, 9, 835437517789791206, 9, 9, 9, 9, 9, 21, 205495987335611690, 9, 9, 9, 9, 9, 1006750466008334934, 9, 1024413441703093346, 9, 1326488146718187830, 9, 9, 9, 358785732361733046, 21, 421440818354308514, 9, 773063829464171142, 9, 9, 7592732108363570, 21, 7776501684057362, 7267080041301850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2537
  | decide +kernel

theorem ok_root_11_8_8_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.l suffix2538 = some suffix2539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.l ([690248586545330354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2539
  | decide +kernel

theorem ok_root_11_8_8_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.r suffix2539 = some suffix2540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.r ([2198316726154689506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2540
  | decide +kernel

theorem ok_root_11_8_8_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.l suffix2540 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.l ([4668573179280274] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_11_8_8_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.r suffix2541 = some suffix2542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.r ([1972583192908184870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2542
  | decide +kernel

theorem ok_root_11_8_8_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.l suffix2542 = some suffix2543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.l ([1460200669863474938] ++ tail) = some tail from by
      intro tail
      rfl) suffix2543
  | decide +kernel

theorem ok_root_11_8_8_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.r suffix2543 = some suffix2544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.r ([2639563280162486850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2544
  | decide +kernel

theorem ok_root_11_8_8_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.l suffix2544 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.l ([1076419001668999434] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_11_8_8_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.r suffix2545 = some suffix2546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2546
  | decide +kernel

theorem ok_root_11_8_8_b13_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.l suffix2546 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.l ([6949753719716570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

theorem ok_root_11_8_8_b13_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.r suffix2547 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

theorem ok_root_11_8_8_b13_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.l suffix2547 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.l ([6537037753601010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_11_8_8_b13_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.r suffix2548 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_11_8_8_b13_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.l suffix2548 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_11_8_8_b13_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.r suffix2549 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_11_8_8_b13_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.l suffix2549 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.l ([6148923978136514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

theorem ok_root_11_8_8_b13_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.r suffix2550 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.l T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

theorem ok_root_11_8_8_b13_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.l suffix2550 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.l ([0, 239, 5, 239, 239, 243, 5, 243, 243, 5, 5, 7390155714345242, 430059281300062150, 5, 5, 7503899807749898, 1200192152697568154, 239, 239, 239, 239, 239, 239, 239, 239, 233409618062079242, 1669288213534996842, 239, 239, 881743014764999526, 5, 243, 243] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_11_8_8_b13_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.r suffix2583 = some suffix2614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.l T5_8.r.r ([0, 5, 5, 3144284208096055086, 17, 5, 5, 3553785837709229646, 17, 5, 2469539606034685934, 5, 5, 5, 5, 3271312805087861570, 3415357787627875334, 3261787100200750462, 3433055784486284630, 3609003217166957034, 5, 3635378808899656774, 3635603238120287430, 5, 5, 2676978237144264254, 3145203296737316254, 5, 5, 2965146559608978766, 3316278269408316710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2614
  | decide +kernel

theorem ok_root_11_8_8_b13_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.l suffix2614 = some suffix2647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.l ([0, 5887622402263674, 1549500713411768318, 5259488047775022, 17, 243, 243, 608899596610136594, 17, 21, 735698384679497726, 21, 960536023213256702, 6924229738506578, 546264952679301118, 6405999201733442, 870142681624072190, 239, 239, 203620757274688526, 1882768086789578750, 243, 243, 816267949169768586, 243, 247, 247, 6617757824048190, 1140812293048774654, 243, 243, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix2647
  | decide +kernel

theorem ok_root_11_8_8_b13_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.r suffix2647 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.l T4_8.l.r T5_8.r.r ([0, 17, 17, 2298113237014982654, 2505045302510956542, 17, 3207124381585051646, 17, 17, 3715476787923636142, 17, 17, 2523416595236384766, 3135844554409021246, 2379073173226860542, 247, 3324881174801157854, 2576971891740528638, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_11_8_8_b13_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.l suffix2666 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.l ([0, 5, 5, 1343085424205100722, 2135186716917496062, 5, 5, 1632388469265264758, 5, 5, 5, 331797656441451698, 5, 5, 5, 5, 5, 1939363718001143814, 2902535778011706294, 215, 243, 5, 5, 2010972926583984134, 3082064037316391582, 1372485651764605502, 5, 243, 243, 5, 5, 1237170792374989038, 2344343832855835954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_11_8_8_b13_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.r suffix2699 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.l T5_8.r.r ([0, 5, 3805951739002092522, 5, 5, 5, 5, 5, 5, 4220511933398153858, 3905665026436914190, 5, 4103681913166755762, 4265741512437365538, 5, 5, 3298359541472689074, 3545882350559894678, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_11_8_8_b13_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.l suffix2720 = some suffix2753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.l ([0, 689056957666470242, 1805949595339242290, 1095411003452811170, 17, 1514759206370018150, 2666136531948582538, 1478304503213245890, 17, 51977221768771346, 852359202268511534, 222543184979298634, 689355929696931838, 700451235457987874, 1649768903762508018, 735970739549005634, 1040336685037206758, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix2753
  | decide +kernel

theorem ok_root_11_8_8_b13_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.r suffix2753 = some suffix2774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.l.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.l T3_11.r.r T4_8.l.r T5_8.r.r ([0, 17, 17, 2855920710146629630, 17, 3126144917445803366, 17, 3922641907446811838, 17, 17, 4120799793359714794, 17, 17, 3360385655106969598, 3572424913441336926, 2891774921374060542, 17, 3599155016784411750, 3914486932212833734, 3314655279889288910, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2774
  | decide +kernel

theorem ok_root_11_8_8_b13_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.l suffix2774 = some suffix2775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.l ([7622469330303974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2775
  | decide +kernel

theorem ok_root_11_8_8_b13_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.r suffix2775 = some suffix2776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.l T5_8.r.r ([1740774060754730502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2776
  | decide +kernel

theorem ok_root_11_8_8_b13_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.l suffix2776 = some suffix2792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.l ([0, 21, 21, 7134136262483750, 159659450492415998, 21, 124404588327063550, 475105650831634430, 7698019166759210, 7477312378584854, 21, 267939638828445694, 21, 21, 7956502055935366, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2792
  | decide +kernel

theorem ok_root_11_8_8_b13_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.r suffix2792 = some suffix2803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.l T4_8.l.r T5_8.r.r ([0, 1803349544620072958, 1902605357975916542, 1, 1, 2037686434498826238, 2929047711672684374, 1938229793021571070, 1272707795311775742, 1326855934096703486, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2803
  | decide +kernel

theorem ok_root_11_8_8_b13_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.l suffix2803 = some suffix2804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.l ([1151294234129582286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2804
  | decide +kernel

theorem ok_root_11_8_8_b13_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.r suffix2804 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.l T5_8.r.r ([2353130845021141962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_11_8_8_b13_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.l suffix2805 = some suffix2830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.l ([0, 7574191376177322, 475499203560856750, 7126308033399330, 6465943310602126, 7705394540992250, 1173477981142219258, 7160955996367026, 267629934278892910, 7855795227019098, 145835003018739422, 7328815799929154, 247, 8061696555406578, 1290835454118762698, 115476255950219090, 401480150593044478, 8088659394791586, 377251242305838002, 21, 7556512430558670, 17297524930246458, 998541282889873818, 7820525081061546, 205775807630613542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2830
  | decide +kernel

theorem ok_root_11_8_8_b13_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.r suffix2830 = some suffix2849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_8.r.r.v).add T3_11.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_0.l.r T2_8.r.r T3_11.r.r T4_8.l.r T5_8.r.r ([0, 1965390328537759742, 1847884409054318590, 5, 2000768490351624190, 2271828728369307646, 3145149721315712766, 2082203745485533182, 2991658422415896574, 2533081281755659406, 3433273955941129878, 2307127751258275838, 3279672787457699838, 1561069022264999558, 2650333604365115350, 1362453980921982974, 13, 1506594818794692406, 2640921905643749374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2849
  | decide +kernel

theorem ok_root_11_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.r T4_8.l T5_8.r suffix2537 = some suffix2849 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.l T2_8.r T3_11.r T4_8.l T5_8.r suffix2538 = some suffix2849
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2550)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2546)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2542)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2540)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2539)
            · exact ok_root_11_8_8_b13_b0
            · exact ok_root_11_8_8_b13_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2541)
            · exact ok_root_11_8_8_b13_b2
            · exact ok_root_11_8_8_b13_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2544)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2543)
            · exact ok_root_11_8_8_b13_b4
            · exact ok_root_11_8_8_b13_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2545)
            · exact ok_root_11_8_8_b13_b6
            · exact ok_root_11_8_8_b13_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2548)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2547)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2547)
            · exact ok_root_11_8_8_b13_b8
            · exact ok_root_11_8_8_b13_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2548)
            · exact ok_root_11_8_8_b13_b10
            · exact ok_root_11_8_8_b13_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2549)
            · exact ok_root_11_8_8_b13_b12
            · exact ok_root_11_8_8_b13_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2550)
            · exact ok_root_11_8_8_b13_b14
            · exact ok_root_11_8_8_b13_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2774)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2666)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2614)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2583)
            · exact ok_root_11_8_8_b13_b16
            · exact ok_root_11_8_8_b13_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2647)
            · exact ok_root_11_8_8_b13_b18
            · exact ok_root_11_8_8_b13_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2720)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2699)
            · exact ok_root_11_8_8_b13_b20
            · exact ok_root_11_8_8_b13_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2753)
            · exact ok_root_11_8_8_b13_b22
            · exact ok_root_11_8_8_b13_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2803)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2776)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2775)
            · exact ok_root_11_8_8_b13_b24
            · exact ok_root_11_8_8_b13_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2792)
            · exact ok_root_11_8_8_b13_b26
            · exact ok_root_11_8_8_b13_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2805)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2804)
            · exact ok_root_11_8_8_b13_b28
            · exact ok_root_11_8_8_b13_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2830)
            · exact ok_root_11_8_8_b13_b30
            · exact ok_root_11_8_8_b13_b31

theorem ok_root_11_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_8.r T5_8.l suffix2849 = some suffix2854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_8.r T5_8.l ([0, 9, 15246837545199890, 942776721975477994, 6854222240647466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2854
  | decide +kernel

theorem ok_root_11_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.r T4_8.r T5_8.r suffix2854 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.r T4_8.r T5_8.r ([0, 1279028946991934034, 94583743977455318, 2242800081031507806, 0, 17, 17, 393240844772272858, 17, 9, 17, 1369981893248497738, 17, 1676331770054977090, 17, 17, 564553878889961946, 1171066795814551550, 987935777651853242, 1522223824967503030, 9, 17, 2621101857721830406, 6608248393772534, 1388588698380824574, 0, 9, 5608673151873006, 6863301666679530, 384373935330988030, 259055698394622234, 50781343958249398, 9, 491682311164141566, 7020814345654038, 7407774554065394, 7055384978230790, 6493358735380318, 0, 1991798266435080190, 2135609525688840190, 17, 17, 1406997654363475966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_11_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_8.l T5_8.l suffix2898 = some suffix2905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_8.l T5_8.l ([0, 2028523600967229446, 376398012582797974, 826897923603619846, 1078827235611869190, 808277384914936742, 1741243356893347846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2905
  | decide +kernel

theorem ok_root_11_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_8.l T5_8.r suffix2905 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_8.l T5_8.r ([0, 2811319288406360318, 3778933327649441426, 1560255374499178242, 2721945462401108610, 0, 13, 13, 2595792487316733958, 4166418989715014622, 13, 13, 1245381633895875190, 2919980876796733874, 13, 13, 239, 239, 239, 239, 13, 4122029506328462006, 13, 9, 13, 2245426294804619270, 3555278944433939722, 13, 3415052325634902090, 3072988764594415930, 0, 13, 13, 3162344532689603718, 13, 9, 2578658228693172790, 9, 13, 3217412275486255858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_11_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_8.r T5_8.l suffix2945 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_11_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_8.r T5_8.r suffix2945 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_8.r T5_8.r ([2460262817463278918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_11_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_8.l T5_8.l suffix2946 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_8.l T5_8.l ([0, 2361780696414298118, 2334231883465637894, 2595484101102313478, 1506782678083862534, 0, 1, 2082988189045530630, 1596670073540247558, 1956588861033046022, 1, 1, 2163806829474258950, 1326963693516611590, 1624034185786695686, 1025099803138097158, 1299538132854538246, 1, 1903195523694305286, 1407835101871587334, 1704826472363122694, 1, 13, 1, 1885295860752154630, 1362913806885142534, 1677963689419653126, 1, 1, 1957133690226139142, 1078800470620545030, 1434013558917185542, 2272033622555418630, 1722656367768010758, 2136495072519151622, 2209414789827108870, 2056178698110205958, 2443285268784750598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_11_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_8.l T5_8.r suffix2984 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_8.l T5_8.r ([0, 3018567756165046278, 4183852545723208526, 3170736446677786942, 3090756737916616710, 3296977286911401990, 0, 2695029386182598662, 4427653787635630086, 2712393771954962438, 3967882375280247874, 2758167355449753606, 3923790717971857414, 2775716132640890886, 4363996678242746430, 239, 239, 239, 239, 239, 239, 239, 239, 2785347720689508358, 4149173803368865798, 13, 3950527683654951702, 1, 3762136206266769414, 2848107986555985926, 4121681795871686662, 2448629584701497350, 4185756478368575494, 239, 239, 2587593330316173318, 3735554017522216966, 2821781910317846534, 4158066679418847238, 0, 4391747331686033362, 9, 4562154673240246778, 4607858335317747066, 4607243145936455522, 3806951662768916786, 9, 3914471229811280706, 3734621501515844686, 4239147487257138994, 3887989775724702266, 4418557625649203538, 3977670651369933698, 9, 4607648238082476186, 4608254391414973490, 4607727111399130626, 9, 9, 3941858037234412034, 9, 4257487616086099442, 9, 4437038466196686786, 9, 0, 13, 13, 2837971452329992198, 3742499964368331946, 13, 13, 239, 239, 13, 13, 243, 243, 2117545045573227746, 3170542932009253178, 13, 3833099842613363534, 2244477065104233310, 3333613699524843522, 2487671256452874246, 3707227751079674986, 2379215618517169094, 3279253845486073770, 3841578905045649914, 0, 1, 3662854146415955974, 2811902816936099846, 3914295520933822470, 1, 3662462866816794630, 2587434537062449158, 3609206207802822662, 219, 243, 1, 3474203506170638342, 2632171603968622598, 3608740221693382662, 1, 1, 3743761301674229766, 1, 1, 3519451183799463942, 2632347989454471174, 3708075229850525702, 1, 1, 3501076292058275846, 4607594418386277006, 0, 2856380875952414726, 3895622042856030710, 2900687561570652366, 17, 2874610301882482694, 3922801523912130566, 2946013218895110150, 17, 2891926488769118214, 243, 2351723095406940710, 3350686565311563346, 2586696293114216454, 3877941067163222022, 2550039250340503686, 3526326556007490454, 2901843448067473414, 4085178148031422470, 3018308908571602950, 3751727186685408094, 1, 3734380389253332998, 2973575698693226502, 4021723202313355318, 2613938364199215110, 4121391619794239494, 2613270858307448870, 3598763128886449274, 2686092247042211846, 3698593222665445382, 2694616293068726278, 4066759250168504350, 3931650155784636002, 2947803229802897414, 3645412226164622770, 0, 13, 13, 2677182977159593990, 3725809497479889742, 13, 13, 3726214117674922646, 3996060434315036754, 3046749780801183750, 4608901114529648790, 3217412175154577414, 4608070417068696502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_11_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_8.r T5_8.l suffix3149 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_8.r T5_8.l ([2235407589960004430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_11_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_8.r T5_8.r suffix3150 = some suffix3157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_8.r T5_8.r ([0, 2432348418182772818, 3350686383723199494, 2927348055488271498, 3431750627998836938, 3405794441024401950, 4508173593401972618] ++ tail) = some tail from by
      intro tail
      rfl) suffix3157
  | decide +kernel

theorem ok_root_11_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.l T4_8.l T5_8.l suffix3157 = some suffix3164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.l T4_8.l T5_8.l ([0, 7550481575020186, 7708811711005566, 7383519862597442, 21, 332650531999145990, 197208403830871370] ++ tail) = some tail from by
      intro tail
      rfl) suffix3164
  | decide +kernel

theorem ok_root_11_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.l T4_8.l T5_8.r suffix3164 = some suffix3277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.l T4_8.l T5_8.r ([0, 412751712977062546, 9, 7181868769734390, 2100774100545678902, 0, 7994464609187250, 2200116651153476362, 7181578159155722, 1983408058983648934, 239, 239, 239, 239, 8222037914130498, 1471174939115740198, 21, 1088008958039715766, 8547081366730114, 1633506423524219522, 239, 239, 8795943410528742, 9, 520900228079257634, 2325980835265309870, 1201659455225319430, 1755198296016319722, 239, 239, 8679838042019506, 9, 8038350776723946, 1570035096174611902, 189148901033014046, 2029885201470224618, 8337237962147570, 476444402939025718, 0, 9, 9, 9, 9, 9, 9, 3091064108689329446, 9, 9, 9, 9, 9, 9, 9, 2632171480454475182, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 13, 1901938998336520190, 339771081932479042, 2054723105419263998, 13, 2027543178814660606, 1236135586286776318, 7321444448357178, 6460379175771590, 21, 1361823282294988798, 13, 1051665278121293898, 2442450728099872254, 21, 1434479026735624190, 7656232677530202, 1425533588976283646, 205199345371323606, 1569156368576176126, 2415806137776344558, 7866525246434326, 9, 8160773506562834, 2011343234947345478, 7734576027717014, 1677971670182170454, 1408284656417450218, 9, 1750800240914957762, 9, 0, 13, 13, 13, 44129996654426386, 1840146615915814542, 13, 13, 9, 2668553091855985766, 810145112522410386, 9, 8689754142011070, 2137594073490042294] ++ tail) = some tail from by
      intro tail
      rfl) suffix3277
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_08
