import MUB6Joint.FirstArithmetic.Parts.Slab06_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_4.v).add v.v) T1_6 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 5, 0, 737036025687176562, 0, 1290573249729525178, 1380741939145471330, 1218006057326999434, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 33814511827809906, 0, 0, 2389918471507725582, 0, 0, 2659895567365373062, 3317464827137936790, 9, 2884811953705815158, 9, 2713718456841256662, 0, 3010770867618299294, 3546611099437735438, 3208595403414429086, 3442333416702066238, 3001482030479802158, 2569735184524759038, 0, 2928651058584133630, 5, 5, 0, 1759256374391081826, 430747595883583986, 1714325750846060498, 0, 0, 1831347619498998762, 1353711432415312490, 1228479949794614234, 1164463998398101378, 1209552762509981610, 1714017149837637362, 1741126725468682082, 0, 1876542920403761954, 2227339279157779394, 1191881659763079794, 1731723710081006274, 9, 9, 2317332304436648546, 9, 2533294023267179458, 1776980321442896482, 2136713605196692250, 9, 9, 9, 9, 1903167435557395942, 1434556108491455542, 1948345152866086142, 2299132698347199942, 1389696703681625214, 1830512355792911622, 9, 9, 9, 0, 2560182816373472422, 5, 5, 5, 2812622156280183738, 5, 5, 2821057652438359238, 3099814112612318662, 2433519785724607418, 5, 9, 3154411667966328014, 2722172339754916642, 5, 2308068674461761038, 5, 2631932203533033206, 2919775131070889806, 2190421763563715894, 5, 2875461169952972054, 2596079955439672430, 5, 0, 5, 1488934405698222266, 5, 5, 1200238274828826962, 5, 5, 9, 5, 5, 5, 5, 9, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2479444565123562050, 2515420516864760610, 2074076670104434650, 2074085508853528778, 1758806596826922342, 2190790846930968238, 1159661210933656218, 1452201595197455146, 1929925962699372938, 2019980405775530498] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix157 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 5, 5, 5, 0, 1660528546562437742, 0, 1786047768339412130, 1903167540931064906, 1371523213648983122, 1713778939840689110, 2227074261258859478, 2191187492986680410, 2173217049214448698, 5, 5, 2578593324470366958, 2506509256396632846, 2461218268300440150, 2470154995832451726, 5, 5, 5, 0, 5, 7337877423752054, 0, 5, 5, 5, 6045324837123538, 2741966838252068870, 3358251564584040574, 0, 0, 2434593012521629234, 2371613029155469058] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix194 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2894653483212640398, 0, 2785388862392758934, 2542132463668942066, 0, 2785010690740450014, 2450965358127797690, 1180529274776450810, 0, 0, 9, 1308885347808594482, 0, 0, 0, 2020797102200699074, 1732759982397761730, 2381986817953821818, 1975603137029773426, 0, 9, 2065886261579126994, 13, 9, 1471314035915791066, 2101818516322957626, 1777880091310070234, 9, 13, 9, 13, 9, 9, 9, 9, 1390329425367611138, 9, 9, 9, 1948317742374889122, 2426522072579872226, 0, 2345224350149384234, 2129416326756702338, 2624494716028844090, 2101898570218468706, 1768944356016297258, 1, 9, 2272929085683614834, 1, 2362445875963111634, 2813342400466576858, 9, 0, 9, 9, 9, 1939940816509812742, 2010945864564286738, 2641793860021772294, 0, 0, 1143522887740283714, 13, 548705827525281634, 1363350609773799114, 0, 17, 13, 1044603516025107602, 1832292602487817022, 1, 2245510614957074666, 2867473556024280474, 287000387710453186, 1597755248097976326, 1470944505521710178, 2596889830079246342, 0, 3066948429692285166, 0, 3184041933254135870, 3665284226169274374, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add v.v) T1_6 T2_4 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix280 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 9, 1209674455129254458, 979173335698336950, 2091825278243334626, 9, 0, 574860387356945194, 6993855938907566] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_6.v).add v.v) T1_6 T2_4 T3_3 T4_6 v

theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_3_6_1 : run_root_3_6 T5_1 suffix289 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix289 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_2 ([3351397869084513618] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix290 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_3 ([0, 2074445169327593586, 0, 9, 1462175144373525394, 2173744405154896338, 1813816787049929394, 9, 1479996320893942910, 2272568913634007610, 1948591026461481746, 9, 2119145943270239010, 9, 2398729820244310634, 2154884649741974582, 9, 2488520698591837034, 9, 9, 9, 1417184129292367802, 9, 9, 1471016476285974698, 9, 9, 9, 2002097338580272970, 9, 9, 2082819397777401898, 2570369370559616618, 0, 2417044784364394674, 2219163305849657642, 2489423641570187266, 2299960170190477754, 5, 2822121743458646138, 2732427493284935970, 2957814869564331890, 2777094688937613802, 2921403961804068986, 2182814027497960970, 1822864638170281482, 2264384870690067594, 9, 1948671016058230602, 2345102381156406834, 9, 2362755075388880202, 2768528054912709294, 9, 2470525133514069602, 2867273338634376290, 0, 1560788817454046542, 2074410727296211810, 9, 2587230935430732902, 9, 1551817670230284754, 9, 9, 0, 5, 2767753783256554106, 2092469750608173170, 5, 2596248043267340234, 2848845798202939010, 3765444832523483086, 0, 13, 3406876369568381442, 2947518605066708258, 3353256408808530462, 3082169600777250338, 3510434220223632254, 3593878038692485650, 0, 3216741470305253234, 3645032499505370442, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1489295496321167974, 1, 1561133359831905166, 1, 9, 1, 9, 1, 0, 9, 9, 0, 1650950454659847410, 9, 2668350708692578686, 2243418764826469570, 3558830817954345138, 2404928621906380562, 3395721450511057158] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_3_6_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_3.l T4_6.l T5_4.l suffix406 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_3.l T4_6.l T5_4.l ([0, 665560914007473542, 1089453587458694318, 387305529469238838, 647340193858584222, 8159028262776742, 1390606214030695598, 297119574422355966, 13, 2092748867582077730, 1723765958505335846, 1731897947690724670, 1227890612894502494, 0, 13, 13, 13, 13, 3037871547747409846, 1, 2992985643161755174, 2795284329490620414, 13, 13, 13, 13, 2623487528623537758, 2083627318400560966, 2749852656112508246, 2246201107749855174, 2740370347852308094, 2236538737301856254, 2767638845703855302, 2416947008808951582, 13, 13, 13, 13, 3226160638032977318, 13, 3460532536793636326, 3028697145076965006, 1579641974503632478, 142805768508705338, 539531803150424186, 8318349836274074, 142559778551475002, 584326233283066314, 8116314670623458, 1024903518946896362, 0, 1542878859766860146, 1759386340091521026, 369132449141623218, 1794799359059364386, 611328472742358110, 2002290783906732282, 468132476688477098, 13, 13, 13, 13, 13, 2848095841650534706, 2245255527886383698, 9, 9, 8002171588219654, 9, 7372942009681394, 9, 7848386441601974, 9, 1024842443817743118, 9, 852975110338901498, 9, 979463323302744870, 143468683047250322, 1033532864158526178, 7266104890453214, 0, 9, 719142185577319958, 2209183984234412474, 872981772542180670, 9, 1227539320056462878, 2371085112919038538, 1535, 9, 2235702971136715762, 2937965919194966490, 1535, 9, 2406487913741847806, 3009865544335383122, 1535, 9, 7082774605760186, 9, 151664653953180866, 9, 583156662150072274, 9, 1535, 9, 1235420842745313058, 9, 1535, 9, 9, 9, 1535, 0, 8352412048404086, 72054043930807758, 8995457215798558, 107167756098162686, 21, 1535, 8960281902608014, 1551859513998466342, 958290361320561070, 711063038899257014, 1686686028286881342, 818379704107433966, 1535, 881953594825424894, 7993709558539994, 21, 1535, 21, 475262713996507290, 7886061476554550, 485123892969470058, 6395471786334722, 21, 1535, 7795040470432130] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_3_6_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_3.l T4_6.l T5_4.r suffix546 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_3.l T4_6.l T5_4.r ([0, 990128059164413950, 8080510210223230] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_3_6_4_b2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.l suffix550 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.l ([1868427634791160354] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_3_6_4_b2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.r suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_3_6_4_b2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.l suffix551 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.l ([2336740946940532842] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_3_6_4_b2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.r suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_3_6_4_b2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.l suffix552 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.l ([2012077119252732586] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_3_6_4_b2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.r suffix553 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.r ([1400361479470849246] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_3_6_4_b2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.l suffix554 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.l ([2381381445236037962] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_3_6_4_b2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.r suffix555 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.r ([2120788401262172818] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_3_6_4_b2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.l suffix556 = some suffix557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.l ([2516672172773751314] ++ tail) = some tail from by
      intro tail
      rfl) suffix557
  | decide +kernel

theorem ok_root_3_6_4_b2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.r suffix557 = some suffix558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.r ([2165743244172462914] ++ tail) = some tail from by
      intro tail
      rfl) suffix558
  | decide +kernel

theorem ok_root_3_6_4_b2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.l suffix558 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.l ([3057693886978725866] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_3_6_4_b2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.r suffix559 = some suffix560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.r ([2787724275502860546] ++ tail) = some tail from by
      intro tail
      rfl) suffix560
  | decide +kernel

theorem ok_root_3_6_4_b2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.l suffix560 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.l ([0, 2993284761696345494, 2831739693794598862, 2948319520579656846, 2831722642682158638, 2948064399656492302, 2813369577663110806, 5, 2804397944940273006, 13, 13, 13, 13, 3528658474114227838, 13, 3398221691535498574, 3389636334866931486, 2768017180590087122, 2426495253339971102, 2777121527491992258, 2534564657625046086, 2776804782394842026, 2525113161460227382, 2776928219574573778, 2588216727779154930, 3492515130846199006, 3074199333970533798, 3483763524910455746, 3353818335086362062, 3451824876954852574, 3290213786795024118, 3334978100931861402, 3272419900286573926] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_3_6_4_b2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.r suffix593 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.r ([0, 2426758928639180798, 17, 2525636042581917694, 2147615319832633342, 2624856255281241966, 17, 13, 13, 13, 13, 3110844114141683710, 2723847012781035518, 1787837205634072574, 17, 2031120087574265446, 2021611279667544062, 1481557812861620222, 2228724622788926990, 1715868512398663406, 2597389518342065838, 13, 2823075274807193350, 2210990739547156254, 2777427950680580094, 2210445313840033790, 3003025935294603262, 2372970921877458942] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_3_6_4_b2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.l suffix621 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.l ([0, 5, 3299652775578705366, 2777209780341578226, 2597615456017718018, 5, 2633296987876760330, 5, 3380365966578817674, 3381051614457502806, 3336099734942128850, 3254089594370529970, 3200494767150472186, 3164571901053901546] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_3_6_4_b2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.r suffix635 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.r ([0, 2660841454070406694, 3246211767960952830, 2372769845813976198, 17, 3129997434181648158, 17, 3102307969694441118, 2562544601832333238, 3102326124445703374, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_3_6_4_b2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.l suffix646 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.l ([1071502294903936514] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_3_6_4_b2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.r suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.l T5_4.l.r ([360285576560453418] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_3_6_4_b2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.l suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.l ([1859764668835304366] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_3_6_4_b2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.r suffix649 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.l T4_6.r.r T5_4.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_3_6_4_b2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.l suffix649 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.l ([0, 1606582599747115202, 954207363819116898, 1813748268358703178, 1804512250539546922, 1336582220567026106, 5, 1606754286337792290, 1876613541876734122, 1116345334356777370, 2056801687598798858, 1526049986863700106, 2065500869113157930, 1552631548291848698, 2191680969361070242, 1822838901455198506, 989735304128632258, 8716257360811442, 1354509272909616522, 1336200029324449490, 548681762083968754, 1606442395027642010, 1043989708381623962, 1228122443470763170, 8628176507311162, 1543497691277825074, 468180339802510118, 1543075229855651330, 566572972760897010, 1813396811818210754, 1151996934861362578] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_3_6_4_b2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.r suffix680 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.l T5_4.l.r ([189149134568454474] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_3_6_4_b2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.l suffix681 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.l ([2039275515201721914] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_3_6_4_b2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.r suffix682 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.l T3_3.l.r T4_6.r.r T5_4.l.r ([1373596299835922066] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_3_6_4_b2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.l suffix683 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.l ([0, 1975902659458881138, 918730817941604194, 2174400186565244098, 17, 2200783835657140154, 1062846083816470810, 2372123412421154450, 1571753644578404106, 13, 13, 3038100745239078170, 2471680156375549290, 3001526478783490026, 2134152076818150722, 3154965946369218178, 2804867364403070746, 1372061013903008102, 44559292642934790, 1, 1, 1614991596889228014, 8486747639922822, 1804433421675295110, 792122256449339398, 2181890068365722102, 1200896748210081798, 1, 1, 2343808729106694982, 1272699333513531406, 2497204173277741502, 2121064199339196422] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_3_6_4_b2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.r suffix716 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.l T5_4.l.r ([0, 666529851379108346, 1571092170527808210, 1778917829399021802, 8557011196277818, 17, 764452649553622014, 783070138554380438, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_3_6_4_b2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.l suffix725 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.l ([0, 17, 2480298159218103722, 17, 3308423027615855834, 3238084283080332190, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_3_6_4_b2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.r suffix738 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.l T4_6.r.r T5_4.l.r ([0, 17, 1372963005913124870, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_3_6_4_b2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.l suffix742 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.l ([0, 1535, 1535, 2488847746946045906, 1539, 2488434158934694226, 1535, 2560667940819048594, 1535, 3091387717285230810, 1535, 3235811133688608706, 1539, 3145255295895542162, 1535, 3208613914577213618, 1535, 1839925339192341602, 1535, 2011343909246358342, 1539, 2037872633743652250, 1535, 2191259178742412482, 1535, 2487730557754459266, 1535, 2623102764373312326, 1539, 2595649951892579746, 1535, 2731013310878807210, 1535] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_3_6_4_b2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.r suffix775 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.l T5_4.l.r ([0, 1535, 504400650430925714, 1539, 1535, 549436681482972374, 1535, 999797030791842650, 1535, 1089550752515874014, 1539, 1454430871673125642, 1535, 1535, 1535, 1539, 1535, 8565857944000250, 1539, 17, 1535, 8521955186124746, 1535, 63049403746977386, 1535, 512519659350652674, 1539, 531035898591048978, 1535, 1535, 1535, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_3_6_4_b2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.l suffix807 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.l ([0, 2561028752330987282, 2192476946695198562, 1, 2336618814931736162, 2605836084445190138, 1539, 5, 2435244922111006642, 3263123457570772634, 1539, 3227297365534709154, 3165122138390664554, 3154834979452622810, 1539, 3128007178976237330, 3029446956163274610, 1, 1373139913503084550, 1, 1, 2326560835960312914, 1813828150937785238, 1, 1, 1, 1539, 1, 1, 2848371084628464534, 1539, 1, 2732254646369259542] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_3_6_4_b2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.r suffix840 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.r T2_4.l.r T3_3.l.r T4_6.r.r T5_4.l.r ([0, 17, 1814667330165152114, 17, 2048784408239937602, 1539, 17, 2589567459133589098, 1539, 1539, 3801035393987494754, 2130200536666319194, 756604116676420070, 17, 855683480846562070, 585467183859869010, 1301540032766857766, 17, 1539, 765610648179348198, 1, 17, 1539, 1539, 1539, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_3_6_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_6.l T2_4.l T3_3.l T4_6.r T5_4.l suffix549 = some suffix866 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.l T2_4.l T3_3.l T4_6.r T5_4.l suffix550 = some suffix866
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix646)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix556)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix551)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix551)
            · exact ok_root_3_6_4_b2_b0
            · exact ok_root_3_6_4_b2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_3_6_4_b2_b2
            · exact ok_root_3_6_4_b2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix554)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix553)
            · exact ok_root_3_6_4_b2_b4
            · exact ok_root_3_6_4_b2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
            · exact ok_root_3_6_4_b2_b6
            · exact ok_root_3_6_4_b2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix560)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix558)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix557)
            · exact ok_root_3_6_4_b2_b8
            · exact ok_root_3_6_4_b2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
            · exact ok_root_3_6_4_b2_b10
            · exact ok_root_3_6_4_b2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix621)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix593)
            · exact ok_root_3_6_4_b2_b12
            · exact ok_root_3_6_4_b2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix635)
            · exact ok_root_3_6_4_b2_b14
            · exact ok_root_3_6_4_b2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix683)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix649)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix648)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix647)
            · exact ok_root_3_6_4_b2_b16
            · exact ok_root_3_6_4_b2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix649)
            · exact ok_root_3_6_4_b2_b18
            · exact ok_root_3_6_4_b2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix681)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix680)
            · exact ok_root_3_6_4_b2_b20
            · exact ok_root_3_6_4_b2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix682)
            · exact ok_root_3_6_4_b2_b22
            · exact ok_root_3_6_4_b2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix725)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix716)
            · exact ok_root_3_6_4_b2_b24
            · exact ok_root_3_6_4_b2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix738)
            · exact ok_root_3_6_4_b2_b26
            · exact ok_root_3_6_4_b2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix807)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix775)
            · exact ok_root_3_6_4_b2_b28
            · exact ok_root_3_6_4_b2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix840)
            · exact ok_root_3_6_4_b2_b30
            · exact ok_root_3_6_4_b2_b31

theorem ok_root_3_6_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_6.l T2_4.l T3_3.l T4_6.r T5_4.r suffix866 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_6.l T2_4.l T3_3.l T4_6.r T5_4.r ([0, 1571752400444755870, 2400134205840108550, 261206098645826282, 1715517690169034562] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_3_6_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_3.r T4_6.l T5_4.l suffix871 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_6.l T2_4.l T3_3.r T4_6.l T5_4.l ([0, 737095999444492142, 142946419308396542, 1615377679299648678, 773789334242336558, 1, 1, 1768192546795691166, 1133571958529597022, 1623442138317217694, 1, 2146317478257499814, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2038926389327126526, 1543948441314406398, 1, 1, 2209702874965876502, 1, 1, 1, 2704781164967493630, 2200870827457056766, 1, 1, 2803614341419925502, 1, 1, 2235959290814799414, 1641941368844886014, 187288229396651078, 21, 674081901488659250, 7883484677504054, 21, 1060969531486247882, 7619859819175318, 1078120667709680642, 6809154855267878, 0, 9, 1659498371586743702, 2487994208489577098, 1535, 9, 1938457996405292342, 9, 2190994213141748674, 9, 2586289057786031542, 9, 1535, 9, 2685241230225014094, 9, 2874696137481288926, 9, 9, 9, 1535, 9, 9, 9, 1632267114994129034, 9, 9, 9, 1535, 9, 9, 9, 9, 0, 602040683188846590, 21, 1535, 80859572718612478, 988901921509294078, 21, 1516069874885991886, 539690328459329534, 1839438980322193286, 1115212943381344254, 1535, 1255255737670758398, 2055225001179680766, 1, 1535, 443583572186738686, 21, 1535, 21, 21, 295393148942047738, 21, 348071124693617450, 21, 1535, 1535, 1149532058148612882, 21, 1535, 1551, 9, 6299406862593918, 1640913030189849646, 0, 1, 1, 1848967026219949286, 1007532698480156526, 2046905636389657702, 1, 1, 1, 2487676883202744046, 1803859805921263614, 1, 2577626138411015622, 1, 21, 988525218962209378, 21, 1416112053864635042, 21, 9, 21, 1811750894896511602, 6387866084159094, 2063829466165598890, 1014833757666442582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_3_6_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_3.r T4_6.l T5_4.r suffix1014 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_6.l T2_4.l T3_3.r T4_6.l T5_4.r ([0, 224579091814014974, 377358706805202942, 1088746057855758334, 1, 21, 7698224196603350, 6731014997339838, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_3_6_4_b6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.l T5_4.l.l suffix1024 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.l T5_4.l.l ([2110826775230552826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_3_6_4_b6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.l T5_4.l.r suffix1025 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.l T5_4.l.r ([1660902192925645958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_3_6_4_b6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.r T5_4.l.l suffix1026 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.r T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_3_6_4_b6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.r T5_4.l.r suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.l T4_6.r.r T5_4.l.r ([2183276086761102050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_3_6_4_b6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.l T5_4.l.l suffix1028 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.l T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_3_6_4_b6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.l T5_4.l.r suffix1029 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.l T5_4.l.r ([1813624598609009750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_3_6_4_b6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.r T5_4.l.l suffix1030 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.r T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_3_6_4_b6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.r T5_4.l.r suffix1030 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.l T3_3.r.r T4_6.r.r T5_4.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_3_6_4_b6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.l T5_4.l.l suffix1031 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.l T5_4.l.l ([0, 5, 2795109227977252302, 5, 5, 3388924221374602694, 3335232534161137518, 3245292946714533414, 3226979472695631470, 5, 2785662662783015810, 2578857590557514918, 5, 2623981831086676922, 5, 2614684283662507070, 5, 3316611807338044526, 3208903287109590582, 3226768878038162298, 3146055717622914238, 3226452167325916198, 3118664632676392294, 5, 3064824094974286934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_6_4_b6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.l T5_4.l.r suffix1056 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.l T5_4.l.r ([0, 2597434418507292558, 2255508351885008894, 2642470779802885702, 2372822029104734206, 2624148466808397430, 1, 5, 2453500035308986110, 3047380380723642366, 2687426815950061566, 3155695650503450622, 2795720095447056382, 1, 1, 3065342604179676886, 2858590342532562942, 2228179162420485782, 1706394906140368894, 2363278741603360022, 1868859018995310550, 2353888809575259542, 1895220790228426726, 2444013844859722886, 2111323564341730862, 2885224414709129214, 2354279276604469246, 2993548712485068558, 2516743329279606782, 2929979322921918326, 2471104801355194366, 2921122142403698134, 2633538067763445758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_3_6_4_b6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.r T5_4.l.l suffix1089 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.r T5_4.l.l ([2813300227128171026] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_3_6_4_b6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.r T5_4.l.r suffix1090 = some suffix1113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.l T4_6.r.r T5_4.l.r ([0, 5, 5, 3128744833733107406, 2904035365159804926, 5, 2930793312547774358, 2453359805046201358, 2093881057295212030, 5, 17, 5, 2255403825718369534, 5, 5, 2984621180469648742, 2697292183513546750, 2975675914542652470, 2814500548152139446, 2912220831146843310, 2723689624529542822, 5, 2759736357289991518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1113
  | decide +kernel

theorem ok_root_3_6_4_b6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.l T5_4.l.l suffix1113 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.l T5_4.l.l ([2560579635825875946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_3_6_4_b6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.l T5_4.l.r suffix1114 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.l T5_4.l.r ([2218684149705743806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_3_6_4_b6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.r T5_4.l.l suffix1115 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.l.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.r T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_3_6_4_b6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.r T5_4.l.r suffix1116 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_4.l.r.v) T1_6.l.l T2_4.l.r T3_3.r.r T4_6.r.r T5_4.l.r ([2588120494372821946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_3_6_4_b6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.r.l T4_6.r.l T5_4.l.l suffix1117 = some suffix1118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_4.l.l.v) T1_6.l.r T2_4.l.l T3_3.r.l T4_6.r.l T5_4.l.l ([1606432868823734570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1118
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_04
