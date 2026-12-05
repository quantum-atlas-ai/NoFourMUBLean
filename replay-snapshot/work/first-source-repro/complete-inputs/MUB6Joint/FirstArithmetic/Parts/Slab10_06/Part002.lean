import MUB6Joint.FirstArithmetic.Parts.Slab10_06.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6_9_1 : run_root_6_9 T5_1 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_2 : run_root_6_9 T5_2 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_3 : run_root_6_9 T5_3 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_4 : run_root_6_9 T5_4 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_5 : run_root_6_9 T5_5 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_6 : run_root_6_9 T5_6 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_7 : run_root_6_9 T5_7 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_8 : run_root_6_9 T5_8 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_9 : run_root_6_9 T5_9 suffix1500 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_6_9_10 : run_root_6_9 T5_10 suffix1500 = some suffix1503 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_10 ([0, 7906005982672530, 8143344957053218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1503
  | decide +kernel

theorem ok_root_6_9_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_9.l T5_11.l suffix1504 = some suffix1505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_9.l T5_11.l ([2576058067869659218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1505
  | decide +kernel

theorem ok_root_6_9_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_9.l T5_11.r suffix1505 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_9.l T5_11.r ([2066648569106432006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_6_9_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_9.r T5_11.l suffix1506 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.l T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_6_9_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_9.r T5_11.r suffix1506 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.l T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_6_9_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.r T4_9.l T5_11.l suffix1506 = some suffix1575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.r T4_9.l T5_11.l ([0, 8601803636122238, 792342428297248774, 13, 8118079462384606, 8539890953135402, 0, 17, 1, 378302246000239454, 1107885231392584022, 17, 17, 1986086319589360182, 2625597252401258534, 17, 17, 207165150319183058, 1116892017869660750, 17, 17, 1125882311747338478, 1, 2571554506926374918, 1, 17, 1080863709341082102, 1895865356767789062, 1427640579790447978, 17, 17, 21, 0, 21, 8435297172542738, 21, 17, 21, 21, 21, 21, 8118156536309426, 21, 72057359635527698, 21, 21, 21, 21, 13, 629976180431229606, 13, 13, 13, 13, 8083271956956778, 242675408252085086, 62997614900144114, 666532630246471170, 21, 21, 13, 21, 21, 8839340634671202, 13, 1436014169251643398, 7603566968407498, 7960341655413318, 369119244225979778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1575
  | decide +kernel

theorem ok_root_6_9_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.r T4_9.l T5_11.r suffix1575 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.r T4_9.l T5_11.r ([0, 1, 404998261096509446, 0, 1823799002245296134, 1, 17, 17, 1, 17, 17, 1968045753466159110, 2643110343761432582, 17, 17, 1, 1, 17, 2525920223380979718, 1, 17, 17, 2787040118309330950, 17, 8804252433777118, 1868570511232372742, 1008805532599162466, 2237839188164613410, 2237320158096089094, 1160881589091983366, 2273063396445667334, 1328535499019408078, 2445419153461350542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_6_9_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.r T4_9.r T5_11.l suffix1608 = some suffix1609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.l T3_6.r T4_9.r T5_11.l ([1202460229012416802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1609
  | decide +kernel

theorem ok_root_6_9_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.r T4_9.r T5_11.r suffix1609 = some suffix1610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.l T3_6.r T4_9.r T5_11.r ([2760125030053451554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1610
  | decide +kernel

theorem ok_root_6_9_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.l T4_9.l T5_11.l suffix1610 = some suffix1613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.l T4_9.l T5_11.l ([0, 2409423258348892910, 2859149163335292698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1613
  | decide +kernel

theorem ok_root_6_9_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_6.l T4_9.l T5_11.r suffix1613 = some suffix1614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_6.l T4_9.l T5_11.r ([4570851711356985530] ++ tail) = some tail from by
      intro tail
      rfl) suffix1614
  | decide +kernel

theorem ok_root_6_9_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.l T4_9.r T5_11.l suffix1614 = some suffix1614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.l T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1614
  | decide +kernel

theorem ok_root_6_9_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_6.l T4_9.r T5_11.r suffix1614 = some suffix1615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_6.l T4_9.r T5_11.r ([3336734150665791370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1615
  | decide +kernel

theorem ok_root_6_9_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.r T4_9.l T5_11.l suffix1615 = some suffix1780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.r T4_9.l T5_11.l ([0, 8644987675203674, 0, 2346048094999544906, 3139006793077432622, 17, 17, 99078131170559778, 2423, 1008805298747189474, 1661826991790671610, 2696606838982694618, 3485061713818383474, 2534724041217320978, 3030401217506649770, 1124877240777652698, 2423, 1544099575380625970, 2039882313376032986, 2787058017012417342, 3467453267127877638, 17, 1427138703854109850, 1472196669330853894, 1670508988411651874, 2139208779480900882, 2966660441091225002, 3601909580460946270, 3147283976463738290, 1984796849545262954, 2623, 2021226178033371290, 2453853071208621866, 1089368186339854898, 1544732954241001682, 7532283370940866, 0, 21, 2423, 8364213753350938, 8971350447151634, 21, 21, 21, 21, 7197739627465734, 2423, 8284623073242406, 8961870603627758, 21, 6757979074595778, 21, 7629203886902414, 7752971289430106, 2623, 8874961781033450, 639510722578221002, 21, 2623, 21, 8030169030953522, 7374141522475754, 2623, 611758374096505698, 936448512875301386, 21, 2623, 21, 7831861373668346, 8275810018651058, 8944407493102506, 1133849247070132962, 0, 2975385280606345346, 3673592133660088074, 3201071303610787874, 1912333458407816018, 2687031024914790850, 2002969174001511162, 2489564246806497842, 3064840451803577058, 2831410675399510786, 3682494428338410962, 2398643585902270754, 3047266969964042114, 2714559888178702498, 5, 2102457358358997690, 7496711743396942, 0, 6801021363773222, 673306635304697334, 476324019300929198, 872956973411782262, 21, 6343892461866438, 21, 7452740433317542, 1812329823213714830, 1750493996862512766, 294098330034372606, 475518473488535550, 862502971693333622, 2623, 1264229842697276418, 1642738644704422722, 21, 6212199638302030, 21, 7637792635375214, 2235730301558979482, 2155686571686235122, 735425043961478782, 565705072088023038, 729141264815115774, 1616324965202129438, 2039504777160984290, 7445038949988434, 0, 413389979594650874, 1174735811643212030, 1026389298466736050, 1400619265167017290, 21, 484308481011979418, 13, 44464247049324698, 1164720269403191298, 1407686007096079538, 1489652369458628914, 1841214615370057642, 6679573113723578, 6662110061951274, 7841068781693938, 8223947927546610, 2435272738188673030, 2237848784956466102, 13, 934932326417810310, 13, 2722948148287247110, 2435399469343565346, 231737232535320754, 745121322387895610, 953482640934529482, 1192433094907660330, 702129910547818778, 2300031050886453082, 0, 1758719615149324754, 2326164011411830802, 2200969717557659946, 15193688007245102, 510474980375395218, 430827018417646910, 638177224740760734, 5, 1460566559838698534, 1380786562097306902, 2929646713582638610, 1649929940881111178, 1678271235561843138, 5, 9, 1534604390531713794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1780
  | decide +kernel

theorem ok_root_6_9_11_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.l suffix1781 = some suffix1814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.l ([0, 3656621443298680838, 3845394318913175558, 17, 17, 2431, 2427, 2301337924564804898, 17, 4611365601115746542, 4610908385627078846, 17, 17, 2427, 2427, 2431, 2427, 3656217183704760326, 1, 17, 17, 2627, 3318218720276275206, 2697654940470772534, 17, 4520977769465925638, 4484632305371758598, 3710541604162159558, 17, 3890570741925056518, 4124274078455160838, 3093777462868354298, 3783021505497768614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1814
  | decide +kernel

theorem ok_root_6_9_11_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.r suffix1814 = some suffix1840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.r ([0, 1, 17, 3538965136441409542, 3736912439733821446, 17, 17, 4610662267357618310, 21, 17, 17, 4520634127029977094, 4538398159312486406, 4107280095479136982, 4611621655742755110, 1, 1, 17, 1, 1, 17, 1, 4223111438407081990, 4240976415331180550, 4350474913020534950, 4503298207976194054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1840
  | decide +kernel

theorem ok_root_6_9_11_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.l suffix1840 = some suffix1841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.l ([2454459684545300138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1841
  | decide +kernel

theorem ok_root_6_9_11_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.r suffix1841 = some suffix1842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1842
  | decide +kernel

theorem ok_root_6_9_11_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.l suffix1842 = some suffix1875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.l ([0, 2627, 2427, 828661452688070642, 1634805605992617434, 2635, 7436117100615594, 8135559642421874, 476712274296314114, 2423, 2427, 2423, 2427, 2423, 2427, 2423, 2431, 2623, 2627, 1391611637509526938, 2112187415124259718, 2623, 2627, 8496714432968930, 657191000191538890, 2623, 2427, 2431, 2431, 2623, 2623, 2623, 2627] ++ tail) = some tail from by
      intro tail
      rfl) suffix1875
  | decide +kernel

theorem ok_root_6_9_11_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.r suffix1875 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.r ([0, 2480778259303010310, 3137960611082989574, 2373131834767709282, 2868246172957414278, 890220792015631714, 1831411399599854566, 1372708405843597162, 5, 2427, 4069874454724784134, 2427, 3584607934207759278, 2427, 2200177747052606786, 2635, 2192222100557666106, 2876642078351327238, 3236753997915258886, 2778720057289765262, 3273904772947644542, 1246199329459441910, 2272905377303539718, 1598126259454350658, 2219411669988152386, 2427, 3871479202764636166, 2627, 4071252201090314342, 2627, 2627, 2627, 2525761529563845818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

theorem ok_root_6_9_11_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.l suffix1908 = some suffix1941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.l ([0, 17, 17, 17, 17, 324029862392109866, 1107391997196376466, 17, 5, 1553740428976298658, 17, 17, 17, 117092702545395070, 1026582002461055850, 17, 17, 17, 17, 17, 17, 513410036765137394, 1229253378828146778, 17, 17, 1887007015747721498, 2409424392544810890, 17, 17, 540431256006409170, 1220474602577336850, 1152920676236368794, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1941
  | decide +kernel

theorem ok_root_6_9_11_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.r suffix1941 = some suffix1965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.r ([0, 17, 5, 5, 17, 17, 17, 17, 1751371014018701738, 5, 5, 17, 17, 1814474773770540834, 5, 5, 17, 17, 17, 17, 1913799985208498266, 2435944657260123914, 17, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1965
  | decide +kernel

theorem ok_root_6_9_11_b13_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.l suffix1965 = some suffix1996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.l ([0, 4484371372545103122, 4610313936237220874, 3809294314025674458, 4611242395599185170, 2427, 2427, 3201449101818890482, 4287308445899908850, 13, 13, 3916979993224144986, 13, 3492647069418150218, 13, 3475600695433919058, 4079126571043932426, 4493335347030791078, 4610305758367847102, 3746077278806377946, 4421889541018346506, 4015680935939798266, 4610129475831165678, 3282250592141535042, 4106751942081357114, 4609953373389108514, 4403434826757015074, 3934079186062276562, 4321370973388101210, 3452951430211520706, 4169212332912658306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1996
  | decide +kernel

theorem ok_root_6_9_11_b13_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.r suffix1996 = some suffix2029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.r ([0, 4610190997592073054, 21, 4610952228312998978, 21, 4483869996898698266, 4609909506215207718, 4611242224588375346, 4610890656361661506, 13, 21, 13, 21, 13, 13, 4331205005436094378, 13, 4610200291658089006, 21, 4610935086863770374, 21, 4609997775653823054, 4609927639248503238, 4611137323988616054, 4610855965617447622, 21, 21, 21, 21, 4555549358383568170, 4609575151090046026, 4610564847714469402, 4610402283789190442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2029
  | decide +kernel

theorem ok_root_6_9_11_b13_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.l suffix2029 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.l ([2922665957205699026] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_6_9_11_b13_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.r suffix2030 = some suffix2031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.r ([3999192685965887394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2031
  | decide +kernel

theorem ok_root_6_9_11_b13_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.l suffix2031 = some suffix2064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.l ([0, 2423, 2427, 2423, 2427, 2423, 2427, 2423, 2431, 2523889364991998938, 3073372500423670258, 2489303323248819814, 2431, 789251520792002558, 2639, 934946619951509502, 2639, 2623, 2427, 2431, 2431, 2623, 2623, 2623, 2635, 2902209703268317746, 3564229674890213490, 2741303507069991746, 2639, 1379298465196014942, 2639, 1052216341600190462, 2639] ++ tail) = some tail from by
      intro tail
      rfl) suffix2064
  | decide +kernel

theorem ok_root_6_9_11_b13_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.r suffix2064 = some suffix2097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.r ([0, 2427, 2427, 2427, 2427, 2427, 2427, 2427, 2427, 13, 13, 2427, 4141825123510421570, 2427, 13, 2427, 2427, 2427, 2427, 2427, 2427, 2427, 2427, 2427, 2427, 3987612020780701386, 4383946380510565706, 2427, 4610384373989271122, 2427, 2427, 2427, 2427] ++ tail) = some tail from by
      intro tail
      rfl) suffix2097
  | decide +kernel

theorem ok_root_6_9_11_b13_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.l suffix2097 = some suffix2129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.l ([0, 1922955702802091110, 2571552896538581754, 17, 17, 288193594669064190, 1125897975168761398, 1107884125727432214, 1643812258381462766, 2408701634803649734, 3066560895063395422, 2417867739257891854, 2859484093472795594, 1143216871766077438, 1733530938128879614, 1517464790959664862, 1995092341543255694, 2237838498509490770, 2805687660995414330, 17, 17, 702560244803325494, 1481682671612075078, 1337567878153198846, 1823956432111205322, 2561613302448917258, 3075269598386268762, 2868262886367005306, 1480925605797932590, 2030733792516746742, 1787390660741270782, 2156984699779546310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2129
  | decide +kernel

theorem ok_root_6_9_11_b13_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.r suffix2129 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.l T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.r ([0, 3202056612869691738, 3765006437831686090, 17, 17, 1976902117075459074, 2616078901352339954, 17, 5, 3936142015667178386, 4584660130574834130, 17, 17, 2598573322153795414, 3476774992308403510, 2553538420836474198, 3075955788984892454, 3382200975519307674, 3891107604982248962, 17, 17, 2431, 2868632632982247538, 17, 17, 3791684548679084378, 4611647153441630162, 17, 17, 2431, 2631, 2652617930114178070, 3129999302005693146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_6_9_11_b13_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.l suffix2162 = some suffix2163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.l ([3205598276995690502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2163
  | decide +kernel

theorem ok_root_6_9_11_b13_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.r suffix2163 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.l T5_11.r.r ([3273076853210021894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_6_9_11_b13_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.l suffix2164 = some suffix2165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.l ([2715669235322708950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2165
  | decide +kernel

theorem ok_root_6_9_11_b13_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.r suffix2165 = some suffix2166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.l T4_9.l.r T5_11.r.r ([3521813200118301014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2166
  | decide +kernel

theorem ok_root_6_9_11_b13_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.l suffix2166 = some suffix2199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.l ([0, 2623, 2376544877524705286, 2058144613756273430, 2688648407468077310, 2623, 1489063781611532294, 630090528692450914, 1292278004009210870, 2623, 2623, 2623, 2627, 2623, 2623, 2623, 2627, 2885412241096974342, 1, 2787727984773611630, 3147628455245750278, 1615072627685294198, 2353618436788920326, 1553161326037287918, 2138752423312568718, 3416581501573459974, 3628144796786999302, 2940110550994199510, 3701676392230846534, 2623, 2627, 2643, 2643] ++ tail) = some tail from by
      intro tail
      rfl) suffix2199
  | decide +kernel

theorem ok_root_6_9_11_b13_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.r suffix2199 = some suffix2229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.l T5_11.r.r ([0, 3137586973470474246, 1, 3156776212325142534, 1, 2218677497293225990, 2759038783177281542, 2048812184078651918, 2633989521221357918, 2627, 3817295587080839174, 3837003884909428742, 3989651060528517126, 2627, 2627, 2627, 3174641052178976966, 1, 2785919668598685702, 1, 2697128211238146054, 3048118333481725958, 3745176660314808326, 1, 3863445009170317318, 3917224133487198214, 2627, 3434067973484969990, 2627, 3493930346407112710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2229
  | decide +kernel

theorem ok_root_6_9_11_b13_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.l suffix2229 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.l ([0, 2085165962227463682, 17, 1026820505522812978, 1553741550620595866, 13, 17, 2301153566357006210, 2760705377842492898, 17, 17, 1098877781079276026, 1688849152337205290, 1481683551753173610, 17, 13, 17, 13, 13, 2661124860018288194, 3120861530931119194, 1796680601987909618, 2256302893869848098, 1922860367412631826, 2238288280561465322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_6_9_11_b13_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.r suffix2254 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.l.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.l T3_6.r.r T4_9.l.r T5_11.r.r ([0, 17, 17, 2084946147012515162, 17, 17, 17, 17, 17, 17, 2265309767608178290, 2760494423245591834, 17, 17, 17, 2526519121647080222, 2886622185282081334, 3539828199327273622, 17, 2760705923747361882, 3229080208099398326, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_6_9_11_b13_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.l suffix2277 = some suffix2278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.l ([3372340022257095654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2278
  | decide +kernel

theorem ok_root_6_9_11_b13_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.r suffix2278 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.l T5_11.r.r ([4610925891867861078] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_6_9_11_b13_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.l suffix2279 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.l ([2922033523271657402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_6_9_11_b13_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.r suffix2280 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.l T4_9.l.r T5_11.r.r ([4071128160477742330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_6_9_11_b13_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.l suffix2281 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.l ([0, 2623, 2623, 2623, 2647, 2623, 2623, 2623, 2623, 3289572622869723186, 4005600502464116306, 2966343300705904962, 3655560714194479074, 2045919715875879626, 2623, 1515445761196379250, 2623, 3744815572035040030, 4564496809472159750, 3056671256123934266, 3691911762609202182, 2623, 2623, 2623, 2623, 3690428650433279578, 4320905845241017442, 9, 3727486890823042658, 2685501677917698178, 2623, 2470640045375109578, 2623] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_6_9_11_b13_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.r suffix2314 = some suffix2347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.l T5_11.r.r ([0, 2627, 4609567459231047734, 2647, 4610926901255151990, 2627, 2627, 2627, 2627, 4609091382793753698, 4609170823011586942, 4610543200718702026, 4610332258541708442, 2647, 2631, 2639, 2631, 4492447960855113734, 4429415210292035590, 4610988996823441606, 4610733807876694094, 2627, 2627, 2627, 2627, 4609171303247270646, 4609224183383274054, 4520304799596315722, 4610271213936780102, 2647, 2651, 2647, 2647] ++ tail) = some tail from by
      intro tail
      rfl) suffix2347
  | decide +kernel

theorem ok_root_6_9_11_b13_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.l suffix2347 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.l ([0, 2525796350396573906, 2994469658546505618, 17, 1508212005475437378, 1977034933105850922, 1760554373635754810, 2094163785098664586, 3156123663403690210, 1958043506847050714, 2639, 2372867382622636826, 3174349924059661914, 2093345696909134154, 2517000721230424058, 2418088698144983306, 9, 2732662642754742610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_6_9_11_b13_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.r suffix2365 = some suffix2397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_6.r.r.v).add T3_6.r.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.l.r T2_6.r.r T3_6.r.r T4_9.l.r T5_11.r.r ([0, 3647913696720807370, 4107280730316256298, 17, 17, 2635, 3247093665839175258, 2508503601249712466, 17, 3719337224737556410, 4503323881886041618, 17, 17, 2639, 2631, 2796513464821979778, 3283121972452096386, 3719610874283492498, 4386504224672006726, 17, 17, 3129938914246112778, 3683943129864057874, 2805741348094408690, 17, 3719117674599491210, 4349902908429296866, 17, 3273358309030914074, 4034853502350411338, 2940347341130230034, 3409038275825842194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2397
  | decide +kernel

theorem ok_root_6_9_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_6.r T4_9.l T5_11.r suffix1780 = some suffix2397 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.l T2_6.r T3_6.r T4_9.l T5_11.r suffix1781 = some suffix2397
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2162)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1965)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1842)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1840)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1814)
            · exact ok_root_6_9_11_b13_b0
            · exact ok_root_6_9_11_b13_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1841)
            · exact ok_root_6_9_11_b13_b2
            · exact ok_root_6_9_11_b13_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1908)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1875)
            · exact ok_root_6_9_11_b13_b4
            · exact ok_root_6_9_11_b13_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1941)
            · exact ok_root_6_9_11_b13_b6
            · exact ok_root_6_9_11_b13_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2031)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2029)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1996)
            · exact ok_root_6_9_11_b13_b8
            · exact ok_root_6_9_11_b13_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2030)
            · exact ok_root_6_9_11_b13_b10
            · exact ok_root_6_9_11_b13_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2097)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2064)
            · exact ok_root_6_9_11_b13_b12
            · exact ok_root_6_9_11_b13_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2129)
            · exact ok_root_6_9_11_b13_b14
            · exact ok_root_6_9_11_b13_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2277)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2166)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2164)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2163)
            · exact ok_root_6_9_11_b13_b16
            · exact ok_root_6_9_11_b13_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2165)
            · exact ok_root_6_9_11_b13_b18
            · exact ok_root_6_9_11_b13_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2229)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2199)
            · exact ok_root_6_9_11_b13_b20
            · exact ok_root_6_9_11_b13_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2254)
            · exact ok_root_6_9_11_b13_b22
            · exact ok_root_6_9_11_b13_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2281)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2279)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2278)
            · exact ok_root_6_9_11_b13_b24
            · exact ok_root_6_9_11_b13_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2280)
            · exact ok_root_6_9_11_b13_b26
            · exact ok_root_6_9_11_b13_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2347)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2314)
            · exact ok_root_6_9_11_b13_b28
            · exact ok_root_6_9_11_b13_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2365)
            · exact ok_root_6_9_11_b13_b30
            · exact ok_root_6_9_11_b13_b31

theorem ok_root_6_9_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.r T4_9.r T5_11.l suffix2397 = some suffix2398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_6.r T4_9.r T5_11.l ([1940214118348417978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2398
  | decide +kernel

theorem ok_root_6_9_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_6.r T4_9.r T5_11.r suffix2398 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_6.r T4_9.r T5_11.r ([3219412385920302018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_6_9_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.l T4_9.l T5_11.l suffix2399 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.l T4_9.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_6_9_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.l T4_9.l T5_11.r suffix2399 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.l T4_9.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_6_9_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.l T4_9.r T5_11.l suffix2399 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.l T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_6_9_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.l T4_9.r T5_11.r suffix2399 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.l T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_6_9_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.r T4_9.l T5_11.l suffix2399 = some suffix2401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.r T4_9.l T5_11.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2401
  | decide +kernel

theorem ok_root_6_9_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.r T4_9.l T5_11.r suffix2401 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.r T4_9.l T5_11.r ([2925993823712124934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_6_9_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.r T4_9.r T5_11.l suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_6.r T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_6_9_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.r T4_9.r T5_11.r suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_6.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_6.r T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_6_9_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.l T4_9.l T5_11.l suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.l T4_9.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_6_9_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.l T4_9.l T5_11.r suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.l T4_9.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_6_9_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.l T4_9.r T5_11.l suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.l T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_6_9_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.l T4_9.r T5_11.r suffix2402 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.l T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_6_9_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.r T4_9.l T5_11.l suffix2402 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_6.r T4_9.l T5_11.l ([0, 1245680699704816342, 1911816546208388962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_6_9_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.r T4_9.l T5_11.r suffix2405 = some suffix2473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_6.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_6.r T4_9.l T5_11.r ([0, 2840534286445928454, 0, 13, 2920904588789915654, 13, 13, 3709148394551406598, 3754131357260570630, 3300125850890248926, 3872355755556519942, 2974437850247229446, 3289794866970378246, 2597520977095254958, 3291418625170055174, 3573512787062448134, 13, 2911976339691192326, 2246636313813812198, 3228764123769643014, 4015893593375883270, 0, 3978994325932167710, 4447394895530332166, 3844845265868137230, 3217129911848268654, 4023212535476842502, 2750110346100000330, 3380816629841052622, 4609180704033452718, 9, 3252999580387636866, 3842882913280455802, 9, 3434410417171957362, 4158514201468940294, 3700378749467517630, 4275290444935459510, 9, 0, 4357331588106727430, 1, 4601709445069144070, 4475401810665996294, 4077492977200697350, 4095656823827922950, 4304340486680002566, 4277085484185722886, 4609233421157822966, 4609277410686464350, 4439108554534568790, 4610210070614671926, 4590383437050802654, 4608608959550877998, 4240677698205066246, 4609981526907142734, 4113627524677824518, 1, 4294994663739719686, 4222822480737361926, 4608600643701838094, 4608741330174423158, 4303622883469361910, 4609893935209988454, 2552198227330058226, 3462307939155199346, 3762541010277650438, 3425852922467107846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2473
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_06
