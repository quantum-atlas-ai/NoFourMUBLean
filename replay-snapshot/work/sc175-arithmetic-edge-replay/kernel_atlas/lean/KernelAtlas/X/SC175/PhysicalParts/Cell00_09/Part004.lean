import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_09.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_1_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_5.r suffix4905 = some suffix4905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4905
  | decide +kernel

theorem ok_root_2_1_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_5.l suffix4905 = some suffix5000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_5.l ([0, 377190450540777470, 8361337132928486, 1948343406730939686, 1669507258304408442, 251354002693287934, 8572954139413638, 0, 2848509177665764414, 2587880942138906978, 13, 13, 115, 2588004087298717970, 115, 3164086607803504562, 2712750758070591486, 2434213196022169070, 13, 13, 2712724713112059902, 2425223588425268942, 115, 3208682798738545266, 2001947002873618430, 1669656791701334858, 3127582821325142810, 2884942595886147738, 115, 1480826664562625314, 115, 115, 2019294182156038142, 1479556461392515070, 3234903951303901022, 2875390038134561786, 115, 1416532811051896830, 115, 2920434830224628790, 1543745118101490354, 583736668539432958, 1650719000078983166, 1209937785611452006, 619818705356509182, 7905085986893446, 1695790618144727038, 908539657539043086, 7654630294654742, 21, 962134725955260414, 260447923440201310, 7769425853304470, 8055093204847546, 0, 862670030068559870, 8265435159588166, 211, 211, 115, 8336233249401958, 115, 115, 1325863938702757886, 538428706647912446, 211, 211, 115, 466406631754584062, 115, 211, 7110590955593678, 7805092108360690, 211, 211, 115, 7849295844588410, 115, 211, 211, 7110543568719638, 211, 211, 211, 211, 115, 211, 8633853235440854, 16213589020848126, 1060599010955775998, 196672657665060862, 7259595367985150, 21, 763299983048519678, 7706710532263790] ++ tail) = some tail from by
      intro tail
      rfl) suffix5000
  | decide +kernel

theorem ok_root_2_1_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_5.r suffix5000 = some suffix5001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_1.r T5_5.r ([8326273095756802] ++ tail) = some tail from by
      intro tail
      rfl) suffix5001
  | decide +kernel

theorem ok_root_2_1_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_5.l suffix5001 = some suffix5002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_5.l ([8697627036118430] ++ tail) = some tail from by
      intro tail
      rfl) suffix5002
  | decide +kernel

theorem ok_root_2_1_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_5.r suffix5002 = some suffix5003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_1.l T5_5.r ([8292870530664866] ++ tail) = some tail from by
      intro tail
      rfl) suffix5003
  | decide +kernel

theorem ok_root_2_1_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l suffix5004 = some suffix5005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l ([287691340583088038] ++ tail) = some tail from by
      intro tail
      rfl) suffix5005
  | decide +kernel

theorem ok_root_2_1_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r suffix5005 = some suffix5006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r ([8934151795788522] ++ tail) = some tail from by
      intro tail
      rfl) suffix5006
  | decide +kernel

theorem ok_root_2_1_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l suffix5006 = some suffix5039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 2443238347301011150, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5039
  | decide +kernel

theorem ok_root_2_1_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r suffix5039 = some suffix5072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r ([0, 2381546590573745498, 2264813640646255398, 3038443215502005570, 2921648692730479558, 2399877648398586854, 17, 3092618352417485906, 2957849013647311486, 2065903189210290818, 1859313751442069210, 3038082575025698786, 2858343210746557930, 2057190658505947690, 1796694365066188106, 3119235329072592730, 2903537536661222626, 1301536253651002666, 1418630084937753350, 1292528980203469026, 2579801731855336174, 1382601493511111690, 1490688022531031558, 115, 2598080013293936966, 8853702307061318, 558442709802223506, 2651010501591775378, 2426371480640107978, 63047100987145454, 711565547970070082, 115, 2444649761931981930] ++ tail) = some tail from by
      intro tail
      rfl) suffix5072
  | decide +kernel

theorem ok_root_2_1_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l suffix5072 = some suffix5073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l ([1237494203855293442] ++ tail) = some tail from by
      intro tail
      rfl) suffix5073
  | decide +kernel

theorem ok_root_2_1_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r suffix5073 = some suffix5074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r ([468372429365291098] ++ tail) = some tail from by
      intro tail
      rfl) suffix5074
  | decide +kernel

theorem ok_root_2_1_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l suffix5074 = some suffix5105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5105
  | decide +kernel

theorem ok_root_2_1_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r suffix5105 = some suffix5134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r ([0, 2445353449273242038, 115, 3012112111610433758, 17, 3300148973112029566, 17, 2138335131629254946, 1832961008607949718, 3254440074657134234, 2984791445895295886, 2255359035911755762, 3434707256271173018, 3111164914270065062, 115, 17, 115, 2598194585883426822, 831, 115, 2571015156547600390, 315249405591771962, 873695555336291570, 115, 1427, 810373347084831034, 1053839935450571686, 115, 1427] ++ tail) = some tail from by
      intro tail
      rfl) suffix5134
  | decide +kernel

theorem ok_root_2_1_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l suffix5134 = some suffix5135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l ([1007093578069618398] ++ tail) = some tail from by
      intro tail
      rfl) suffix5135
  | decide +kernel

theorem ok_root_2_1_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r suffix5135 = some suffix5136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r ([8099140473769502] ++ tail) = some tail from by
      intro tail
      rfl) suffix5136
  | decide +kernel

theorem ok_root_2_1_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l suffix5136 = some suffix5137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l ([1947975321822453406] ++ tail) = some tail from by
      intro tail
      rfl) suffix5137
  | decide +kernel

theorem ok_root_2_1_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r suffix5137 = some suffix5138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r ([854835540023803550] ++ tail) = some tail from by
      intro tail
      rfl) suffix5138
  | decide +kernel

theorem ok_root_2_1_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l suffix5138 = some suffix5139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l ([1569903111830023350] ++ tail) = some tail from by
      intro tail
      rfl) suffix5139
  | decide +kernel

theorem ok_root_2_1_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r suffix5139 = some suffix5140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r ([656486077618170894] ++ tail) = some tail from by
      intro tail
      rfl) suffix5140
  | decide +kernel

theorem ok_root_2_1_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l suffix5140 = some suffix5141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l ([2254176811802958910] ++ tail) = some tail from by
      intro tail
      rfl) suffix5141
  | decide +kernel

theorem ok_root_2_1_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r suffix5141 = some suffix5142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r ([1597556894421424874] ++ tail) = some tail from by
      intro tail
      rfl) suffix5142
  | decide +kernel

theorem ok_root_2_1_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l suffix5142 = some suffix5143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l ([441350831532596718] ++ tail) = some tail from by
      intro tail
      rfl) suffix5143
  | decide +kernel

theorem ok_root_2_1_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r suffix5143 = some suffix5144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r ([8266602929334954] ++ tail) = some tail from by
      intro tail
      rfl) suffix5144
  | decide +kernel

theorem ok_root_2_1_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l suffix5144 = some suffix5177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5177
  | decide +kernel

theorem ok_root_2_1_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r suffix5177 = some suffix5210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r ([0, 207163146473277074, 585465343688393786, 115, 1751896157025837518, 115, 711566339379610446, 115, 1796932488281743582, 8011473080781870, 8582902062966938, 211, 1152917216957285754, 693551569133910718, 8732701873530770, 115, 1427, 8442903769520106, 8829683152942490, 211, 837666734136124214, 8548654462572322, 8979371420161170, 115, 936746132071506518, 7726352053701482, 8135100249327882, 211, 211, 7788139360873234, 8232029054429290, 115, 1427] ++ tail) = some tail from by
      intro tail
      rfl) suffix5210
  | decide +kernel

theorem ok_root_2_1_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l suffix5210 = some suffix5211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l ([8241420021444078] ++ tail) = some tail from by
      intro tail
      rfl) suffix5211
  | decide +kernel

theorem ok_root_2_1_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r suffix5211 = some suffix5212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r ([8601421064177970] ++ tail) = some tail from by
      intro tail
      rfl) suffix5212
  | decide +kernel

theorem ok_root_2_1_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l suffix5212 = some suffix5245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 15, 115, 115, 15, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5245
  | decide +kernel

theorem ok_root_2_1_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r suffix5245 = some suffix5278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r ([0, 115, 846674525744013926, 115, 1427, 115, 831, 115, 831, 115, 8917703236044378, 115, 1427, 115, 153121118454539538, 115, 831, 115, 162128258698949550, 115, 1427, 115, 831, 115, 831, 115, 8346562922063794, 115, 1427, 115, 831, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5278
  | decide +kernel

theorem ok_root_2_1_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l suffix5278 = some suffix5279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l ([133396049717833726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5279
  | decide +kernel

theorem ok_root_2_1_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r suffix5279 = some suffix5280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r ([7725908792175830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5280
  | decide +kernel

theorem ok_root_2_1_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l suffix5280 = some suffix5313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l ([0, 115, 1069220942026199038, 115, 115, 115, 115, 115, 115, 1739676769841328126, 1334634330020065278, 211, 211, 1820724073859411966, 1424680071534440446, 115, 115, 115, 211, 115, 115, 115, 115, 115, 115, 1, 888883997077950462, 211, 211, 1451508443207593982, 987936903504105470, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5313
  | decide +kernel

theorem ok_root_2_1_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r suffix5313 = some suffix5346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r ([0, 169169614345834494, 7690655960534206, 211, 8422651147517518, 187193122170556414, 7752494715079766, 115, 1427, 772071490750386174, 21, 211, 862441339263799294, 853101284119687166, 7005285476503518, 1631897674928902142, 844436088665591806, 7102146513579614, 21, 211, 211, 7111165751922278, 7594607891540882, 115, 211, 240770468785287166, 21, 211, 211, 321809028216385534, 21, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix5346
  | decide +kernel

theorem ok_root_2_1_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l suffix5346 = some suffix5347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l ([628748392840785630] ++ tail) = some tail from by
      intro tail
      rfl) suffix5347
  | decide +kernel

theorem ok_root_2_1_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r suffix5347 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r ([7906764978637934] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_2_1_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l suffix5348 = some suffix5379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 1523724203317243902, 115, 115, 9, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 1095979416990568446, 115, 115, 115, 1217541525443784702, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5379
  | decide +kernel

theorem ok_root_2_1_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r suffix5379 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r ([0, 232220656989589502, 7840751771528170, 115, 1427, 520416011826974486, 7942258755939162, 115, 1427, 952145471686733822, 25019992871325694, 1758007458030923622, 1427, 1159302327071575918, 286193732731072334, 115, 1427, 7120227902180982, 7656386575248202, 115, 1427, 831, 7726995694922482, 115, 831, 420853181448851454, 7067331051662910, 115, 1427, 546910153524006910, 7067597071175262, 115, 1427] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_2_1_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_1.r T5_5.l suffix5003 = some suffix5412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.r T3_2.r T4_1.r T5_5.l suffix5004 = some suffix5412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5005)
            · exact ok_root_2_1_5_b14_b0
            · exact ok_root_2_1_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5039)
            · exact ok_root_2_1_5_b14_b2
            · exact ok_root_2_1_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5073)
            · exact ok_root_2_1_5_b14_b4
            · exact ok_root_2_1_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5105)
            · exact ok_root_2_1_5_b14_b6
            · exact ok_root_2_1_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5135)
            · exact ok_root_2_1_5_b14_b8
            · exact ok_root_2_1_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
            · exact ok_root_2_1_5_b14_b10
            · exact ok_root_2_1_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5139)
            · exact ok_root_2_1_5_b14_b12
            · exact ok_root_2_1_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
            · exact ok_root_2_1_5_b14_b14
            · exact ok_root_2_1_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
            · exact ok_root_2_1_5_b14_b16
            · exact ok_root_2_1_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5177)
            · exact ok_root_2_1_5_b14_b18
            · exact ok_root_2_1_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_2_1_5_b14_b20
            · exact ok_root_2_1_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_2_1_5_b14_b22
            · exact ok_root_2_1_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
            · exact ok_root_2_1_5_b14_b24
            · exact ok_root_2_1_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
            · exact ok_root_2_1_5_b14_b26
            · exact ok_root_2_1_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
            · exact ok_root_2_1_5_b14_b28
            · exact ok_root_2_1_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5379)
            · exact ok_root_2_1_5_b14_b30
            · exact ok_root_2_1_5_b14_b31

theorem ok_root_2_1_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_1.r T5_5.r suffix5412 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_1.r T5_5.r ([0, 18011660445272090, 1134902852178818594, 17, 1481680890817999622, 8283679007320874, 171132607981779714, 8627292954446258, 702558424318908314, 621493692233241962, 8433540121028762, 252198472389035714, 8785813212735130, 684544689241867230, 684544629405991614, 21, 8292123458226842, 21, 8143895219186114, 8644550833416306, 8811488318449218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_2_1_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_5.l suffix5433 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_2_1_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_5.r suffix5433 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_2_1_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_5.l suffix5433 = some suffix5467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_5.l ([0, 828193488297269570, 7839950389779694, 8062980151639910, 7967845867011110, 0, 8240967765235938, 197804722965452738, 459356179756733562, 71291482773919858, 8742186522932690, 278834572303537946, 486386771174044638, 7673825307401098, 8135311310108930, 7857920880548918, 8644733681661938, 7709181444553530, 8188233897064594, 314100471118274558, 8697759331055402, 278219399389780210, 170027893018073386, 341261118288697482, 89736636975289794, 7542210337823586, 52586762387594178, 8135371674286306, 7568718859123506, 7951057124825378, 124653272718908234, 8170702075213938, 8731938521979170, 313838855717395550] ++ tail) = some tail from by
      intro tail
      rfl) suffix5467
  | decide +kernel

theorem ok_root_2_1_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_5.r suffix5467 = some suffix5467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_1.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5467
  | decide +kernel

theorem ok_root_2_1_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_5.l suffix5467 = some suffix5467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5467
  | decide +kernel

theorem ok_root_2_1_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_5.r suffix5467 = some suffix5467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5467
  | decide +kernel

theorem ok_root_2_1_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_5.l suffix5467 = some suffix5593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_5.l ([0, 683824509916027010, 1183881651399169810, 927739242506408798, 1571059750227940642, 1247495279922819318, 8170598337461082, 8442920991119498, 0, 197365969901852674, 8812697059636538, 15, 15, 15, 107900788033983666, 15, 15, 115, 8249952593795106, 15, 15, 15, 115, 15, 15, 278101132851550426, 71414808607463122, 15, 15, 15, 197489244229342834, 15, 15, 70627987011148530, 7995149271578842, 15, 15, 15, 8048054712178818, 15, 15, 0, 207164255550952278, 837667430364688846, 306243524679267014, 900717945423704382, 1080861741506666598, 8636697563018722, 342271780457165734, 639509098149130846, 8742388193629482, 81063603264287582, 15, 729581193784136118, 243193061302334230, 15, 8311559764096778, 8689508707194226, 54041911153316742, 8390827739133586, 15, 162128362348131054, 449506070113556946, 8786445452228282, 0, 15, 278984865985074234, 15, 15, 115, 831, 15, 15, 15, 115, 15, 15, 115, 115, 15, 15, 15, 332570870507640346, 15, 15, 5, 5, 15, 15, 15, 15, 15, 15, 15, 831, 15, 15, 0, 405322793807565374, 15, 1166386248442478598, 17, 831, 17, 8865679608575066, 225178834298188470, 15, 828660480083939598, 831, 17, 15, 831, 15, 15, 8478908995425794, 15, 279222004207751758, 89587768694412666, 15, 405322853920428462, 1151684239683491994, 5, 629091082889599722, 8363894133397578, 1007349685729368442, 314679376841021026] ++ tail) = some tail from by
      intro tail
      rfl) suffix5593
  | decide +kernel

theorem ok_root_2_1_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_5.r suffix5593 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_1.r T5_5.r ([8987703514555658] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_2_1_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_5.l suffix5594 = some suffix5595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_5.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5595
  | decide +kernel

theorem ok_root_2_1_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_5.r suffix5595 = some suffix5595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5595
  | decide +kernel

theorem ok_root_2_1_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_5.l suffix5595 = some suffix5666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_5.l ([0, 21, 268414688223703038, 21, 7506179220553094, 21, 0, 7119894173179398, 7620945460722546, 211, 211, 7137666672279014, 7656275828087594, 211, 211, 1, 21, 211, 211, 211, 211, 211, 211, 7137727061744950, 6944101379554958, 7568220676840314, 7146651945008414, 7550963305315074, 211, 211, 1, 211, 211, 6733389722246902, 21, 211, 211, 0, 8398477009402018, 21, 211, 21, 211, 21, 211, 211, 21, 8065045611681962, 211, 502056879809810430, 7145676325949054, 0, 1, 211, 211, 211, 211, 211, 211, 211, 211, 1, 21, 211, 211, 211, 7382406702837158, 7145720297979526, 21, 6670863815401390, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5666
  | decide +kernel

theorem ok_root_2_1_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_5.r suffix5666 = some suffix5667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_1.r T5_5.r ([7680993232300890] ++ tail) = some tail from by
      intro tail
      rfl) suffix5667
  | decide +kernel

theorem ok_root_2_1_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_5.l suffix5667 = some suffix5668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_5.l ([7985436980137190] ++ tail) = some tail from by
      intro tail
      rfl) suffix5668
  | decide +kernel

theorem ok_root_2_1_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_5.r suffix5668 = some suffix5668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5668
  | decide +kernel

theorem ok_root_2_1_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l suffix5669 = some suffix5670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.l ([7620927626714438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5670
  | decide +kernel

theorem ok_root_2_1_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r suffix5670 = some suffix5671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.l T5_5.l.r ([7924036731562666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5671
  | decide +kernel

theorem ok_root_2_1_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l suffix5671 = some suffix5704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.l ([0, 115, 7691614776982242, 15, 115, 115, 115, 15, 15, 115, 211, 115, 115, 115, 115, 15, 115, 7155594016505102, 7577471818226394, 15, 15, 151262011693653182, 7612785022466730, 15, 15, 150839798792707750, 7181784601631926, 211, 211, 312951793099759182, 7190735237897398, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix5704
  | decide +kernel

theorem ok_root_2_1_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r suffix5704 = some suffix5735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_1.r.r T5_5.l.r ([0, 8091536739399834, 21, 211, 18012727336023170, 8170839023851554, 8504850355222074, 115, 153120836399436726, 7594754465159954, 21, 211, 211, 7638889490299602, 7977273136101602, 115, 211, 21, 211, 21, 7959956121082042, 21, 15, 8584015452312978, 21, 211, 211, 7559862251248314, 21, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix5735
  | decide +kernel

theorem ok_root_2_1_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l suffix5735 = some suffix5736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.l ([7779866850581774] ++ tail) = some tail from by
      intro tail
      rfl) suffix5736
  | decide +kernel

theorem ok_root_2_1_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r suffix5736 = some suffix5737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.l T5_5.l.r ([8126763340077506] ++ tail) = some tail from by
      intro tail
      rfl) suffix5737
  | decide +kernel

theorem ok_root_2_1_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l suffix5737 = some suffix5770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.l ([0, 115, 115, 15, 15, 115, 115, 15, 15, 115, 115, 15, 15, 115, 115, 15, 15, 15, 7656928679434866, 15, 15, 115, 831, 15, 15, 115, 106261199590980734, 15, 15, 115, 831, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix5770
  | decide +kernel

theorem ok_root_2_1_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r suffix5770 = some suffix5803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_1.r.r T5_5.l.r ([0, 8258963187890066, 8628124573562226, 15, 306243326792463078, 831, 831, 15, 831, 7691837788314250, 8056575412172898, 115, 1427, 831, 831, 115, 831, 8030445149403226, 8320475956958882, 15, 8698484996084930, 831, 8434945500706306, 15, 831, 7595184028654218, 7898400423540946, 15, 8109352246974410, 831, 7968898025027690, 15, 831] ++ tail) = some tail from by
      intro tail
      rfl) suffix5803
  | decide +kernel

theorem ok_root_2_1_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l suffix5803 = some suffix5804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.l ([7181251154087606] ++ tail) = some tail from by
      intro tail
      rfl) suffix5804
  | decide +kernel

theorem ok_root_2_1_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r suffix5804 = some suffix5805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.l T5_5.l.r ([7532713134804006] ++ tail) = some tail from by
      intro tail
      rfl) suffix5805
  | decide +kernel

theorem ok_root_2_1_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l suffix5805 = some suffix5836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.l ([0, 211, 211, 115, 211, 115, 211, 115, 115, 1, 211, 211, 211, 1077815588339355646, 546707715155931134, 115, 211, 303583953679073238, 211, 211, 211, 465704744070766486, 96849379638091358, 115, 211, 211, 211, 1, 249619922820276110, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix5836
  | decide +kernel

theorem ok_root_2_1_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r suffix5836 = some suffix5861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_1.r.r T5_5.l.r ([0, 211, 211, 211, 7146513827347766, 21, 211, 211, 21, 211, 211, 6706914756071254, 21, 211, 211, 21, 211, 211, 21, 211, 211, 211, 21, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix5861
  | decide +kernel

theorem ok_root_2_1_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l suffix5861 = some suffix5862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.l ([7234619834543926] ++ tail) = some tail from by
      intro tail
      rfl) suffix5862
  | decide +kernel

theorem ok_root_2_1_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r suffix5862 = some suffix5863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.l T5_5.l.r ([7647452875639778] ++ tail) = some tail from by
      intro tail
      rfl) suffix5863
  | decide +kernel

theorem ok_root_2_1_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l suffix5863 = some suffix5896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 1190370446031769598, 663757410734043134, 115, 115, 1307428911949885438, 789814296968572926, 115, 115, 627807942276407126, 276966976353222166, 115, 115, 789919936575069974, 448077373821984206, 115, 115, 834700742824751102, 420730320263884630, 115, 211, 960757603323039742, 591840717720071966, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix5896
  | decide +kernel

theorem ok_root_2_1_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r suffix5896 = some suffix5929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_1.r.r T5_5.l.r ([0, 7155507346193726, 7559793095998194, 115, 211, 831, 7612749958798002, 115, 831, 114758224356519750, 7120176844836134, 211, 211, 339911817328578278, 7120374245518654, 115, 1427, 7181921755552902, 21, 211, 211, 97254000110009438, 7551220508768914, 115, 831, 78861369206586926, 21, 211, 211, 258978965921709550, 7164337933188222, 211, 7085198740040926] ++ tail) = some tail from by
      intro tail
      rfl) suffix5929
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
