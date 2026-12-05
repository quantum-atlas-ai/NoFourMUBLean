import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_08.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_11_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_11.l suffix11966 = some suffix11971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_11.l ([0, 2082224020831283354, 1523769180198333162, 3333024360400815706, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11971
  | decide +kernel

theorem ok_root_3_11_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_11.r suffix11971 = some suffix11971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11971
  | decide +kernel

theorem ok_root_3_11_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.l suffix11972 = some suffix12005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.l ([0, 2001334986190358690, 2226128137034213690, 207, 2333937683089041762, 1992679338598930354, 2163482061882538074, 207, 2208403803436242994, 1632013634625022586, 1910885113829878442, 1541792314654526226, 1955718920365566738, 1677409935705450818, 1884267792747547034, 207, 1866147969970768330, 2946110616096384802, 2990961894550587426, 3207046715901986506, 3179884380774959106, 2757561577488217650, 2829324665618437946, 207, 3054196989889615570, 827, 2666799478545451418, 827, 2801705157512022450, 2406228218973423650, 13, 207, 2657968200933345458] ++ tail) = some tail from by
      intro tail
      rfl) suffix12005
  | decide +kernel

theorem ok_root_3_11_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.r suffix12005 = some suffix12006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.r ([2630832253917792682] ++ tail) = some tail from by
      intro tail
      rfl) suffix12006
  | decide +kernel

theorem ok_root_3_11_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.l suffix12006 = some suffix12039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.l ([0, 71, 71, 71, 71, 71, 2352299252395284474, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 207, 3342128316335105626, 71, 71, 71, 71, 71, 71, 71, 2846881891064678562, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix12039
  | decide +kernel

theorem ok_root_3_11_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.r suffix12039 = some suffix12040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.r ([3062711625810233786] ++ tail) = some tail from by
      intro tail
      rfl) suffix12040
  | decide +kernel

theorem ok_root_3_11_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.l suffix12040 = some suffix12041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.l ([2145819412604860090] ++ tail) = some tail from by
      intro tail
      rfl) suffix12041
  | decide +kernel

theorem ok_root_3_11_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.r suffix12041 = some suffix12042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.r ([2397519769053874226] ++ tail) = some tail from by
      intro tail
      rfl) suffix12042
  | decide +kernel

theorem ok_root_3_11_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.l suffix12042 = some suffix12075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.l ([0, 207, 2244722648186885858, 71, 207, 207, 2218008690340288034, 207, 207, 207, 1857439605950777514, 71, 71, 207, 1875752813925169082, 207, 207, 207, 3117607741019190554, 207, 207, 207, 2919989956358689906, 207, 207, 207, 207, 71, 71, 207, 2541687716508300906, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix12075
  | decide +kernel

theorem ok_root_3_11_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.r suffix12075 = some suffix12076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.r ([2739397791425873842] ++ tail) = some tail from by
      intro tail
      rfl) suffix12076
  | decide +kernel

theorem ok_root_3_11_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.l suffix12076 = some suffix12105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.l ([0, 1235697090754407478, 13, 1141051173002947814, 1613559698062150750, 1344134938985458370, 13, 1164008640565889850, 1505886542678772554, 13, 807890353928310326, 13, 13, 709180503091416334, 13, 827, 13, 827, 2459563527352732434, 13, 13, 2072838899031804434, 2297785784010639938, 13, 827, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12105
  | decide +kernel

theorem ok_root_3_11_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.r suffix12105 = some suffix12106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.r ([2108643395804244834] ++ tail) = some tail from by
      intro tail
      rfl) suffix12106
  | decide +kernel

theorem ok_root_3_11_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.l suffix12106 = some suffix12139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.l ([0, 71, 71, 71, 71, 71, 1442677998676716530, 71, 71, 71, 1334318929498549782, 71, 71, 429975013020462638, 1078018370456030534, 71, 71, 71, 71, 71, 71, 207, 2414685860569123434, 71, 71, 1964308306395770158, 2261343571570592926, 71, 71, 207, 2036541821686696922, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix12139
  | decide +kernel

theorem ok_root_3_11_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.r suffix12139 = some suffix12140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.r ([2414527531229735874] ++ tail) = some tail from by
      intro tail
      rfl) suffix12140
  | decide +kernel

theorem ok_root_3_11_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.l suffix12140 = some suffix12141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.l ([1524340539681204578] ++ tail) = some tail from by
      intro tail
      rfl) suffix12141
  | decide +kernel

theorem ok_root_3_11_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.r suffix12141 = some suffix12142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.r ([1929224735853046258] ++ tail) = some tail from by
      intro tail
      rfl) suffix12142
  | decide +kernel

theorem ok_root_3_11_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.l suffix12142 = some suffix12175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.l ([0, 207, 1470174173080595026, 71, 71, 207, 1542521746130716970, 207, 207, 207, 1060399546756516834, 207, 835167003578010854, 898911593925864034, 1191285084509743746, 207, 1024704734984669914, 207, 2252956495671617882, 71, 71, 207, 2172401480595630122, 207, 207, 207, 13, 207, 207, 207, 13, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix12175
  | decide +kernel

theorem ok_root_3_11_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.r suffix12175 = some suffix12176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.r ([2063990020643457602] ++ tail) = some tail from by
      intro tail
      rfl) suffix12176
  | decide +kernel

theorem ok_root_3_11_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.l suffix12176 = some suffix12177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.l ([3670460081346282986] ++ tail) = some tail from by
      intro tail
      rfl) suffix12177
  | decide +kernel

theorem ok_root_3_11_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.r suffix12177 = some suffix12178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.r ([3517319938578778074] ++ tail) = some tail from by
      intro tail
      rfl) suffix12178
  | decide +kernel

theorem ok_root_3_11_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.l suffix12178 = some suffix12211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.l ([0, 207, 3742499654141470466, 71, 71, 207, 3913636714277045586, 71, 71, 71, 3481290996037937290, 71, 71, 207, 3553348890132719458, 71, 71, 827, 3859593038613358210, 4183851877304894794, 3922643253318092434, 4354989057494246174, 4030729987285148938, 207, 4120801748281591042, 827, 827, 71, 71, 207, 3760514112730236586, 207, 3841578683053483690] ++ tail) = some tail from by
      intro tail
      rfl) suffix12211
  | decide +kernel

theorem ok_root_3_11_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.r suffix12211 = some suffix12212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.r ([3643420428088436698] ++ tail) = some tail from by
      intro tail
      rfl) suffix12212
  | decide +kernel

theorem ok_root_3_11_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.l suffix12212 = some suffix12213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.l ([3536117351805252478] ++ tail) = some tail from by
      intro tail
      rfl) suffix12213
  | decide +kernel

theorem ok_root_3_11_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.r suffix12213 = some suffix12213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12213
  | decide +kernel

theorem ok_root_3_11_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.l suffix12213 = some suffix12244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.l ([0, 207, 3994947952139555670, 207, 207, 207, 3770409810432488006, 207, 207, 207, 3463655137638925818, 207, 207, 207, 3342559195767788722, 207, 207, 207, 4300946204913476334, 207, 4409032304386302662, 207, 4607428259304779846, 207, 3931651147146282266, 207, 207, 207, 4003946355401839446, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix12244
  | decide +kernel

theorem ok_root_3_11_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.r suffix12244 = some suffix12245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.r ([3859672837961360778] ++ tail) = some tail from by
      intro tail
      rfl) suffix12245
  | decide +kernel

theorem ok_root_3_11_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.l suffix12245 = some suffix12246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.l ([2999687619830122722] ++ tail) = some tail from by
      intro tail
      rfl) suffix12246
  | decide +kernel

theorem ok_root_3_11_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.r suffix12246 = some suffix12247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.r ([3170569318817417642] ++ tail) = some tail from by
      intro tail
      rfl) suffix12247
  | decide +kernel

theorem ok_root_3_11_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.l suffix12247 = some suffix12280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.l ([0, 827, 827, 71, 71, 207, 3143670866305255722, 71, 71, 827, 827, 71, 71, 2666561984859286154, 13, 71, 71, 827, 827, 71, 71, 827, 3499305446028404770, 207, 3589377224187930658, 827, 827, 827, 827, 827, 13, 207, 3350686572811209082] ++ tail) = some tail from by
      intro tail
      rfl) suffix12280
  | decide +kernel

theorem ok_root_3_11_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.r suffix12280 = some suffix12281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.r ([3332672251418282402] ++ tail) = some tail from by
      intro tail
      rfl) suffix12281
  | decide +kernel

theorem ok_root_3_11_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.l suffix12281 = some suffix12282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.l ([2784156951748560698] ++ tail) = some tail from by
      intro tail
      rfl) suffix12282
  | decide +kernel

theorem ok_root_3_11_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.r suffix12282 = some suffix12283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12283
  | decide +kernel

theorem ok_root_3_11_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.l suffix12283 = some suffix12316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.l ([0, 207, 3017930716058413074, 207, 207, 207, 2919229755761821410, 207, 207, 207, 13, 207, 207, 207, 13, 207, 207, 207, 3580388088664573706, 207, 207, 207, 13, 207, 207, 1371, 13, 207, 3368701228532607146, 1371, 13, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix12316
  | decide +kernel

theorem ok_root_3_11_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.r suffix12316 = some suffix12317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.r ([3215913178078750794] ++ tail) = some tail from by
      intro tail
      rfl) suffix12317
  | decide +kernel

theorem ok_root_3_11_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_11.l suffix11971 = some suffix12317 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.l T4_11.r T5_11.l suffix11972 = some suffix12317
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12176)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12076)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12040)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12005)
            · exact ok_root_3_11_11_b2_b0
            · exact ok_root_3_11_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12039)
            · exact ok_root_3_11_11_b2_b2
            · exact ok_root_3_11_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12041)
            · exact ok_root_3_11_11_b2_b4
            · exact ok_root_3_11_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12075)
            · exact ok_root_3_11_11_b2_b6
            · exact ok_root_3_11_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12105)
            · exact ok_root_3_11_11_b2_b8
            · exact ok_root_3_11_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12139)
            · exact ok_root_3_11_11_b2_b10
            · exact ok_root_3_11_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12141)
            · exact ok_root_3_11_11_b2_b12
            · exact ok_root_3_11_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12175)
            · exact ok_root_3_11_11_b2_b14
            · exact ok_root_3_11_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12177)
            · exact ok_root_3_11_11_b2_b16
            · exact ok_root_3_11_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12211)
            · exact ok_root_3_11_11_b2_b18
            · exact ok_root_3_11_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
            · exact ok_root_3_11_11_b2_b20
            · exact ok_root_3_11_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12244)
            · exact ok_root_3_11_11_b2_b22
            · exact ok_root_3_11_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
            · exact ok_root_3_11_11_b2_b24
            · exact ok_root_3_11_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12280)
            · exact ok_root_3_11_11_b2_b26
            · exact ok_root_3_11_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12282)
            · exact ok_root_3_11_11_b2_b28
            · exact ok_root_3_11_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12316)
            · exact ok_root_3_11_11_b2_b30
            · exact ok_root_3_11_11_b2_b31

theorem ok_root_3_11_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_11.r suffix12317 = some suffix12318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_11.r ([3395784483794987594] ++ tail) = some tail from by
      intro tail
      rfl) suffix12318
  | decide +kernel

theorem ok_root_3_11_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_11.l suffix12318 = some suffix12318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12318
  | decide +kernel

theorem ok_root_3_11_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_11.r suffix12318 = some suffix12318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12318
  | decide +kernel

theorem ok_root_3_11_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_11.l suffix12318 = some suffix12331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_11.l ([0, 2353573921379922926, 2533023341543036506, 1668824794297030666, 1623982269120247618, 1983681081465768050, 1804363499618719258, 3681089531986669574, 3671374745123943270, 2631716055007917514, 2955852271854957574, 3027439292120909442, 2731428170371044158] ++ tail) = some tail from by
      intro tail
      rfl) suffix12331
  | decide +kernel

theorem ok_root_3_11_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_11.r suffix12331 = some suffix12332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_11.r ([2866043466312968186] ++ tail) = some tail from by
      intro tail
      rfl) suffix12332
  | decide +kernel

theorem ok_root_3_11_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_11.l suffix12332 = some suffix12333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_11.l ([942734461184002090] ++ tail) = some tail from by
      intro tail
      rfl) suffix12333
  | decide +kernel

theorem ok_root_3_11_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_11.r suffix12333 = some suffix12333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12333
  | decide +kernel

theorem ok_root_3_11_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_11.l suffix12333 = some suffix12448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_11.l ([0, 1077983186578500854, 13, 1149882451541032446, 1856415429200923950, 871362926364511162, 0, 115171467899227622, 13, 7199203132411494, 420967813807582814, 484624597651205106, 13, 52542933394083014, 556427311149747326, 13, 7216623922106030, 60829377408716678, 13, 7454040730586486, 13, 13, 13, 207, 1523505298069499062, 13, 13, 207, 13, 13, 13, 636823937259736790, 13, 13, 13, 13, 13, 1451764362969664542, 672808754580348686, 250077319133646326, 13, 2459528343613450970, 13, 0, 827, 13, 2657132574245330302, 2792240476949355710, 13, 13, 2396302027296414870, 2585330066192870446, 13, 13, 2243126795333279350, 2468104535072308718, 13, 13, 1964202753782234606, 13, 827, 827, 827, 827, 1371, 13, 1371, 13, 13, 13, 2873305133238934686, 13, 1371, 13, 1371, 13, 2981391738256456554, 13, 13, 0, 1371, 13, 207, 13, 1371, 13, 207, 13, 1371, 1371, 13, 1371, 1371, 13, 1371, 13, 1371, 13, 1371, 13, 207, 13, 1371, 1371, 13, 1371, 1371, 13, 2657721911149816394, 13, 2135392316440321238, 13, 13, 1766638105954290634, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12448
  | decide +kernel

theorem ok_root_3_11_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_11.r suffix12448 = some suffix12449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_11.r ([2576753874653760402] ++ tail) = some tail from by
      intro tail
      rfl) suffix12449
  | decide +kernel

theorem ok_root_3_11_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_11.l suffix12449 = some suffix12450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_11.l ([1290329650285430970] ++ tail) = some tail from by
      intro tail
      rfl) suffix12450
  | decide +kernel

theorem ok_root_3_11_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_11.r suffix12450 = some suffix12450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12450
  | decide +kernel

theorem ok_root_3_11_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_11.l suffix12450 = some suffix12463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_11.l ([0, 13, 925968633760016898, 1443372451871984202, 1254924568417519714, 151464250788080750, 13, 2136302710270920714, 13, 2100862898995660418, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12463
  | decide +kernel

theorem ok_root_3_11_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_11.r suffix12463 = some suffix12464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_11.r ([2199730838535825826] ++ tail) = some tail from by
      intro tail
      rfl) suffix12464
  | decide +kernel

theorem ok_root_3_11_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_11.l suffix12464 = some suffix12465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_11.l ([3571363289367839866] ++ tail) = some tail from by
      intro tail
      rfl) suffix12465
  | decide +kernel

theorem ok_root_3_11_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_11.r suffix12465 = some suffix12465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12465
  | decide +kernel

theorem ok_root_3_11_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_11.l suffix12465 = some suffix12481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_11.l ([0, 3895621973113341250, 4012715314744386898, 3760513761138165514, 4517118807489618286, 4021722822482330858, 3562355755314726754, 3490298040875182154, 3670441932042340234, 3562355489236248682, 3661567231439111554, 3913636697880814882, 3697463786741851906, 3976686432018990370, 3742499371637688034, 3967679567436244178] ++ tail) = some tail from by
      intro tail
      rfl) suffix12481
  | decide +kernel

theorem ok_root_3_11_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_11.r suffix12481 = some suffix12482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_11.r ([3616398624333588458] ++ tail) = some tail from by
      intro tail
      rfl) suffix12482
  | decide +kernel

theorem ok_root_3_11_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_11.l suffix12482 = some suffix12482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12482
  | decide +kernel

theorem ok_root_3_11_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_11.r suffix12482 = some suffix12482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12482
  | decide +kernel

theorem ok_root_3_11_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_11.l suffix12482 = some suffix12485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_11.l ([0, 3977197437091291670, 3796798365139256546] ++ tail) = some tail from by
      intro tail
      rfl) suffix12485
  | decide +kernel

theorem ok_root_3_11_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_11.r suffix12485 = some suffix12485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12485
  | decide +kernel

theorem ok_root_3_11_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_11.l suffix12485 = some suffix12486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_11.l ([2927647618456315802] ++ tail) = some tail from by
      intro tail
      rfl) suffix12486
  | decide +kernel

theorem ok_root_3_11_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_11.r suffix12486 = some suffix12486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12486
  | decide +kernel

theorem ok_root_3_11_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_11.l suffix12486 = some suffix12503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_11.l ([0, 13, 3359693781125183842, 3368700842756655530, 13, 3341794066220623882, 13, 3035434900095662882, 13, 13, 13, 3544341125480400970, 17, 3643420566021932794, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12503
  | decide +kernel

theorem ok_root_3_11_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_11.r suffix12503 = some suffix12504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_11.r ([3463276503357540682] ++ tail) = some tail from by
      intro tail
      rfl) suffix12504
  | decide +kernel

theorem ok_root_3_11_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_11.l suffix12504 = some suffix12504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12504
  | decide +kernel

theorem ok_root_3_11_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_11.r suffix12504 = some suffix12504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12504
  | decide +kernel

theorem ok_root_3_11_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_11.l suffix12504 = some suffix12512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_11.l ([0, 3180245021091833394, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12512
  | decide +kernel

theorem ok_root_3_11_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_11.r suffix12512 = some suffix12513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_11.r ([3333323427604883346] ++ tail) = some tail from by
      intro tail
      rfl) suffix12513
  | decide +kernel

theorem ok_root_3_11_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_11.v).add T5_11.v) T1_3 T2_8 T3_3 T4_11 T5_11 suffix11965 = some suffix12513 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_3 T4_11 T5_11 suffix11966 = some suffix12513
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11971)
            · exact ok_root_3_11_11_b0
            · exact ok_root_3_11_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12317)
            · exact ok_root_3_11_11_b2
            · exact ok_root_3_11_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12318)
            · exact ok_root_3_11_11_b4
            · exact ok_root_3_11_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12331)
            · exact ok_root_3_11_11_b6
            · exact ok_root_3_11_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
            · exact ok_root_3_11_11_b8
            · exact ok_root_3_11_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12448)
            · exact ok_root_3_11_11_b10
            · exact ok_root_3_11_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12450)
            · exact ok_root_3_11_11_b12
            · exact ok_root_3_11_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12463)
            · exact ok_root_3_11_11_b14
            · exact ok_root_3_11_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12465)
            · exact ok_root_3_11_11_b16
            · exact ok_root_3_11_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12481)
            · exact ok_root_3_11_11_b18
            · exact ok_root_3_11_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
            · exact ok_root_3_11_11_b20
            · exact ok_root_3_11_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12485)
            · exact ok_root_3_11_11_b22
            · exact ok_root_3_11_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12486)
            · exact ok_root_3_11_11_b24
            · exact ok_root_3_11_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
            · exact ok_root_3_11_11_b26
            · exact ok_root_3_11_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
            · exact ok_root_3_11_11_b28
            · exact ok_root_3_11_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12512)
            · exact ok_root_3_11_11_b30
            · exact ok_root_3_11_11_b31

theorem ok_root_3_11 : run_root_3 T4_11 suffix10195 = some suffix12513 := by
  have h12 : allH [] run_root_3_11 suffix12513 = some suffix12513 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

theorem ok_root_3 : run_root T3_3 suffix2876 = some suffix12513 := by
  have h12 : allH [] run_root_3 suffix12513 = some suffix12513 := rfl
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

theorem ok_root_4 : run_root T3_4 suffix12513 = some suffix12729 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 9, 3708454048192300978, 4527137968344286562, 0, 0, 2660728187036426246, 2940117622763134982, 1346574804356366390, 1526719436921880710, 0, 17, 17, 2373288291327938566, 1355581041379066922, 2364080044083191814, 2714134821283733510, 2854532926313713670, 0, 3191903086384766982, 3308117217365353682, 0, 3182894101879320582, 3565129070913286150, 3826302047233171462, 2661193409036308486, 3137850356121858054, 3003554062100680710, 3556657763762307078, 1, 3636870409337573382, 3381016975322726406, 3835133633906868230, 0, 21, 9, 4456182691035807750, 9, 4311426276766502918, 4536667003010351110, 21, 0, 1417515601994479162, 1283181257042768962, 9, 377984532536678378, 1061647921951123610, 2236612573111063502, 2462447562762440758, 2677604791268627358, 1570036139852449514, 1408508991149909362, 1885068254392354554, 2587726132378232618, 0, 1598775283143660350, 1958360681593254854, 3017409342347621374, 3625395587623449702, 2598416199167086598, 2089668703457326474, 765162240699230226, 17, 2841769652043560586, 17, 2741915850418343942, 3895234758486605830, 3039460194928730118, 4611649185514311746, 2993594962915463174, 3200838878406791174, 2400417657675346602, 2886772172545381046, 2819251676270736186, 2706662393321505182, 1679841175008809222, 2111030521104659366, 17, 2427289042332954630, 0, 9, 4097711100346213826, 9, 9, 3318901111444113374, 3527967479327261542, 4610550098660750130, 4607613354903716922, 3745018879109443590, 2514965615402682170, 3998659503708095706, 3500264476997412842, 2876211655357670150, 2832428531452772358, 3146814270250451878, 3317176949979766790, 3434401906681012230, 4221723420588752902, 0, 1, 3870074140139728902, 13, 2740400786892358278, 2901914646898894066, 1, 13, 3555165291151614910, 0, 1, 3951410659935944710, 1, 4104822447371804678, 3128325352064368646, 3331529024816083230, 3435994592192135174, 4392948519948058630, 3191147373652127750, 3326562166058541062, 1, 4238546953499050382, 4608140452310737070, 0, 4508754134147268870, 4608096290753134894, 4607375534767227830, 3459758468689446282, 4610344610445939166, 4130020757530461826, 3987616056510078982, 4058051124473594954, 4607331726729323350, 3020625392301432838, 3592363204357373958, 0, 4608672034952094930, 21, 4608997941050037890, 4609296214855259818, 4240661282838995934, 21, 21, 4608417674463794402, 4608848052508243250, 4609613864678326422, 21, 4401823093032946034, 0, 3318700552181080070, 2643609779915137726, 0, 4611005340985098674, 0, 21, 21, 21, 21, 21, 4195809215407087622, 0, 17, 3990186548183827610, 3202057034371839618, 3319007797368193142, 4611362484489040378, 2373393274369238234, 3337164088664093574, 2841768411747737758, 0, 4611279058016626130, 4610417538810660730, 2760141699316455578, 4610514081941308478, 4607937759415837850, 21, 21, 4015313172287873030, 4240080571235046794, 4607718763117434770, 5, 3772976943329484806, 3963102378843968586, 4240985366477149634, 3192750776550440966, 4142606509758562310, 4611023865006669934, 3628258382774919174, 4410997136839983110, 0, 4312356573606182918, 4609893620357894358, 0, 4608451661539205582, 21, 4608280799207806002, 4607366636407322178, 4213102807213023238, 4607814662255178678, 4510806138677105414, 3164889539003203590, 3718472168206548998, 3979865055391408134, 0, 4609103000844547802, 4592973351038752034, 4195789713728084490, 4609032040997879894, 4608416288871363430, 3852260435304660998, 4607198322306703742, 2363011834973724678, 0, 1345696675077587718, 2605697419092295710, 0, 1885455170816091746, 2830481575666746030] ++ tail) = some tail from by
      intro tail
      rfl) suffix12729
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
