import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_08.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix1452 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_5 ([0, 2064622720865913258, 980512437791820282, 0, 1344697356363241866, 1821507437106043114, 1007279060527757714, 1425735727017302202, 826766081907362546, 0, 1406499591771799550, 0, 1793809236063513646, 2693548397903465266, 2414237260917841678, 3080470449550310526, 2684426198494223854, 0, 9, 232994274938882978, 259216107336282110, 7691075923824110, 9, 0, 1164254725012048706, 295034149924654814, 1928820467794668242, 1415348538435890662, 673995289189599970, 7506782736264510, 0, 1389583887775168802, 1033782131185011410, 1471, 1425155700273515114, 1164746752171178234, 808971336615475842, 1533769315746371634, 743, 1506501633535687026, 1875427504512104666, 13, 1290654109295352138, 988930663886326418, 1623639092643444890, 1317368101501626906, 1471, 727335415751109806, 1471, 1471, 962076080220551618, 439658798323100678, 1471, 743, 1425208382342408802, 1006312327813262462, 1471, 1496598048852560950, 1150954714535328274, 727607776807472106, 1471, 1150515313610795898, 213942968294485598, 2144698512039193458, 1042903490670455578, 1551229929762171522, 862100494383164798, 0, 924878391056535182, 708714293902888958, 1649381787272072574, 1334121017719627654, 232053977748008614, 87877097365245950, 924983943938239958, 609687972930211838, 9, 1856380244305079614, 9, 1262472441039506806, 969729669586235198, 1361195134721097726, 1289343922912788478, 2035970076641206206, 1802169520836722686, 663915431636062206, 735999131021729790, 1271162827470331902, 1226355100696952830, 1586041121984544742, 2216034896664313574, 1945994686674288638, 924711111206563838, 915835527470366718, 1559107484974616422, 1388172709154406398, 1059941911240286206, 0, 2342355588091456630, 2000090812927262358, 1471, 2612096543083969934, 1471, 1379174606074695422, 1471, 1471, 2432339619591326822, 13, 2936355672777304938, 13, 1928464226471332974, 1622219452228939358, 1471, 2252186838692490614, 2738197135366798790, 2378102567914708814, 3143520758467894218, 2855290442730356150, 2144047671504625406, 687, 1471, 687, 2756211559386357086, 2485995625028763422, 3098484822080691138, 2864297684666654030, 2288118878855700022, 1954940407666548734, 1471, 2576067583174639238, 2000195997589839734, 0, 7471598246817158, 7330749642403446, 363, 6979378116095894, 363, 7647026856815966, 363, 7497729297288662, 304331164874141078, 7076049131163422, 363, 213784638686908350, 363, 7453817459453398, 363, 7234249847746166, 363, 160153916008411134, 363, 592042238134853630, 363, 7497347870797502, 363, 363, 363, 357987144541876222, 363, 780850692373884926, 363, 7233847013486422, 363, 363, 16109302684176382, 0, 363, 537735948970569622, 1471, 1471, 363, 7181516331413174, 363, 743, 363, 960801634992770750, 363, 1471, 363, 249989202830372558, 363, 1471, 363, 687, 363, 687, 363, 363, 363, 363, 363, 1316150359467229182, 363, 1471, 363, 363, 363, 363, 870817089358241790, 1721307439855660822, 2666139746674290094, 2251852562125012990, 619055605136551718, 375931397297524734, 1640304218921111054, 1208099221292408830, 321686184789336062, 2000670863986486838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix820 = some suffix1660 := by
  have h12 : allH [] run_root_8_11 suffix1660 = some suffix1660 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix386 = some suffix1660 := by
  have h12 : allH [] run_root_8 suffix1660 = some suffix1660 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add v.v) T1_8 T2_8 T3_9 v L5

noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add T4_0.v).add v.v) T1_8 T2_8 T3_9 T4_0 v

theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix1660 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix1660 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_9_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_4.l suffix1662 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_4.l ([2839979676691067222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_9_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_4.r suffix1663 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_4.r ([0, 5, 2083357681744966850, 2803423491997561374, 5, 1687524399005029602, 5, 2101064354437355090, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_4.l suffix1672 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_4.r suffix1672 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_4.r ([3019042044094771206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_9_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_4.l suffix1673 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_9_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_4.r suffix1673 = some suffix1676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_4.r ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1676
  | decide +kernel

theorem ok_root_9_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_4.l suffix1676 = some suffix1676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1676
  | decide +kernel

theorem ok_root_9_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_4.r suffix1676 = some suffix1677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_4.r ([2479497944433160214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1677
  | decide +kernel

theorem ok_root_9_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_4.l suffix1677 = some suffix1677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1677
  | decide +kernel

theorem ok_root_9_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_4.r suffix1677 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_4.r ([2208666943198271306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_9_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_4.l suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_9_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_4.r suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_9_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_4.l suffix1678 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_9_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_4.r suffix1678 = some suffix1679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_4.r ([1551871215625221882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1679
  | decide +kernel

theorem ok_root_9_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_4.l suffix1679 = some suffix1679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1679
  | decide +kernel

theorem ok_root_9_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_4.r suffix1679 = some suffix1679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1679
  | decide +kernel

theorem ok_root_9_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_4.l suffix1679 = some suffix1688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_4.l ([0, 5, 5, 3209230119247671302, 3353055071024279558, 2885445557151592526, 5, 3217657454292627870, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1688
  | decide +kernel

theorem ok_root_9_0_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l suffix1689 = some suffix1690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l ([2695846750534496742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1690
  | decide +kernel

theorem ok_root_9_0_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r suffix1690 = some suffix1723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 2281331381755540634, 2038084345578255890, 279, 279, 5, 1207, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 363, 1207, 279, 279, 1207, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1723
  | decide +kernel

theorem ok_root_9_0_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l suffix1723 = some suffix1724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l ([3235874034486816774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1724
  | decide +kernel

theorem ok_root_9_0_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r suffix1724 = some suffix1725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r ([3127480166419263742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1725
  | decide +kernel

theorem ok_root_9_0_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l suffix1725 = some suffix1726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l ([2318001409422783102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1726
  | decide +kernel

theorem ok_root_9_0_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r suffix1726 = some suffix1756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r ([0, 279, 279, 279, 279, 5, 279, 279, 5, 5, 279, 279, 5, 279, 279, 279, 279, 279, 279, 279, 279, 279, 5, 279, 279, 279, 5, 1207, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1756
  | decide +kernel

theorem ok_root_9_0_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l suffix1756 = some suffix1757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1757
  | decide +kernel

theorem ok_root_9_0_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r suffix1757 = some suffix1758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r ([2560826473862656454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1758
  | decide +kernel

theorem ok_root_9_0_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l suffix1758 = some suffix1759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l ([2632348269899903950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1759
  | decide +kernel

theorem ok_root_9_0_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r suffix1759 = some suffix1760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r ([2208922141564999218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1760
  | decide +kernel

theorem ok_root_9_0_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l suffix1760 = some suffix1761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l ([3181338772616770006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1761
  | decide +kernel

theorem ok_root_9_0_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r suffix1761 = some suffix1762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r ([3036854607834772310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1762
  | decide +kernel

theorem ok_root_9_0_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l suffix1762 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_9_0_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r suffix1763 = some suffix1764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r ([1741189534332016186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1764
  | decide +kernel

theorem ok_root_9_0_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l suffix1764 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_9_0_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r suffix1765 = some suffix1766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r ([2461308052372976558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1766
  | decide +kernel

theorem ok_root_9_0_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l suffix1766 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l ([0, 363, 363, 3236102380982185990, 279, 5, 279, 5, 279, 363, 363, 3289864504862568478, 3235707114584273094, 363, 363, 5, 2893890639152279862, 363, 363, 3353151759286128646, 363, 363, 363, 3146320213188505606, 279, 363, 363, 3451905916175937542, 363, 363, 363, 3182120697950253062, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_9_0_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r suffix1799 = some suffix1832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 363, 363, 279, 279, 363, 279, 279, 279, 363, 279, 279, 279, 279, 279, 279, 279, 363, 363, 363, 279, 363, 363, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1832
  | decide +kernel

theorem ok_root_9_0_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l suffix1832 = some suffix1833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l ([3460939254953816070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1833
  | decide +kernel

theorem ok_root_9_0_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r suffix1833 = some suffix1866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1866
  | decide +kernel

theorem ok_root_9_0_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l suffix1866 = some suffix1896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l ([0, 5, 2300228508661576174, 5, 279, 5, 5, 279, 5, 363, 5, 5, 5, 5, 2705552097616588846, 363, 5, 279, 5, 2183565248760377734, 5, 2615673310054182982, 363, 363, 5, 363, 5, 363, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1896
  | decide +kernel

theorem ok_root_9_0_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r suffix1896 = some suffix1929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 363, 279, 279, 279, 1588844759923815522, 1207, 279, 279, 279, 279, 279, 279, 363, 279, 279, 279, 363, 363, 279, 279, 363, 363, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1929
  | decide +kernel

theorem ok_root_9_0_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l suffix1929 = some suffix1930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l ([3092285736418635782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1930
  | decide +kernel

theorem ok_root_9_0_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r suffix1930 = some suffix1963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1963
  | decide +kernel

theorem ok_root_9_0_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l suffix1963 = some suffix1964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l ([3028313064815457022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1964
  | decide +kernel

theorem ok_root_9_0_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r suffix1964 = some suffix1997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 3009657337217217738, 1207, 363, 363, 2622971939680752802, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1997
  | decide +kernel

theorem ok_root_9_0_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l suffix1997 = some suffix1998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l ([3653803171484004534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1998
  | decide +kernel

theorem ok_root_9_0_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r suffix1998 = some suffix2025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r ([0, 3698518749800821070, 1207, 279, 3172375553818751422, 279, 279, 279, 17, 3162999360669610726, 1207, 17, 4355419859035525126, 363, 17, 17, 363, 279, 3914906362734972934, 279, 17, 1207, 17, 3590379650796220934, 363, 17, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix2025
  | decide +kernel

theorem ok_root_9_0_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l suffix2025 = some suffix2026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l ([2425648201819222926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2026
  | decide +kernel

theorem ok_root_9_0_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r suffix2026 = some suffix2059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r ([0, 363, 363, 1207, 279, 5, 363, 5, 1207, 363, 363, 2290224240391017626, 1207, 5, 1207, 5, 1207, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix2059
  | decide +kernel

theorem ok_root_9_0_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l suffix2059 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l ([3037733054022938974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_9_0_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r suffix2060 = some suffix2093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r ([0, 279, 279, 279, 279, 5, 279, 279, 279, 5, 1207, 5, 1207, 5, 1207, 5, 1207, 1207, 279, 279, 279, 2632936655538876870, 279, 279, 279, 3001291544461308534, 363, 3491832017484509430, 1207, 5, 1207, 5, 1207] ++ tail) = some tail from by
      intro tail
      rfl) suffix2093
  | decide +kernel

theorem ok_root_9_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_4.r suffix1688 = some suffix2093 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.l T4_0.l T5_4.r suffix1689 = some suffix2093
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
            · exact ok_root_9_0_4_b17_b0
            · exact ok_root_9_0_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
            · exact ok_root_9_0_4_b17_b2
            · exact ok_root_9_0_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1726)
            · exact ok_root_9_0_4_b17_b4
            · exact ok_root_9_0_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_0_4_b17_b6
            · exact ok_root_9_0_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
            · exact ok_root_9_0_4_b17_b8
            · exact ok_root_9_0_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_9_0_4_b17_b10
            · exact ok_root_9_0_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
            · exact ok_root_9_0_4_b17_b12
            · exact ok_root_9_0_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
            · exact ok_root_9_0_4_b17_b14
            · exact ok_root_9_0_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_9_0_4_b17_b16
            · exact ok_root_9_0_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
            · exact ok_root_9_0_4_b17_b18
            · exact ok_root_9_0_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_9_0_4_b17_b20
            · exact ok_root_9_0_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
            · exact ok_root_9_0_4_b17_b22
            · exact ok_root_9_0_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
            · exact ok_root_9_0_4_b17_b24
            · exact ok_root_9_0_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1998)
            · exact ok_root_9_0_4_b17_b26
            · exact ok_root_9_0_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
            · exact ok_root_9_0_4_b17_b28
            · exact ok_root_9_0_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_0_4_b17_b30
            · exact ok_root_9_0_4_b17_b31

theorem ok_root_9_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_4.l suffix2093 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_4.l ([3406640947167760390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

theorem ok_root_9_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_4.r suffix2094 = some suffix2107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_4.r ([0, 3644875043218501638, 3217815415459450886, 3172313801139679566, 3591253425019801606, 3959915542222172166, 3317087615021748230, 3442942148452265990, 3627238035809308678, 4382010208507515022, 3460701957809631238, 3644839661068611598, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2107
  | decide +kernel

theorem ok_root_9_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_4.l suffix2107 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_4.l ([2651143752290136846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_9_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_4.r suffix2108 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_4.r ([0, 5, 1300728638542443802, 5, 2111011388024418958, 5, 5, 1255345788746192498, 5, 5, 2120356601494762102, 1310042894198895786, 2741532267242319950, 0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 5, 279, 279, 279, 279, 279, 279, 279, 5, 279, 5, 279, 837542688843625914, 1805429469335253710, 1939813157996328002, 0, 5, 1207, 5, 1207, 5, 5, 5, 944623965945157626, 5, 1207, 5, 5, 1174750959859922282, 363, 5, 1207, 5, 117064513819244522, 5, 909337305611761114, 1106898439007893106, 363, 5, 1207, 5, 161705295364421842, 5, 5, 5, 0, 5, 279, 279, 5, 5, 1207, 5, 5, 5, 279, 5, 279, 5, 5, 5, 279, 1475, 1207, 5, 1207, 5, 5, 5, 5, 675009413211223882, 5, 1624846585085031538] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_9_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_4.l suffix2211 = some suffix2212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_4.l ([3128120770434166862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2212
  | decide +kernel

theorem ok_root_9_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_4.r suffix2212 = some suffix2224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_4.r ([0, 5, 5, 5, 3029349261834432518, 3335110526558916614, 2615681552675237918, 5, 2929813402601648390, 3397721631558955014, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2224
  | decide +kernel

theorem ok_root_9_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_4.l suffix2224 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_4.l ([3144737988571764426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_9_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_4.r suffix2225 = some suffix2238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_4.r ([0, 2244616820192835538, 1848871519857932210, 2406851800981116346, 2901605855654450746, 2514125047354063050, 3472283778258859626, 2353001896160826906, 1875602941041678434, 2974058806029317038, 2694536961099486634, 2010315298950027706, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2238
  | decide +kernel

theorem ok_root_9_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_4.l suffix2238 = some suffix2238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2238
  | decide +kernel

theorem ok_root_9_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_4.r suffix2238 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_4.r ([3260613553265727002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_9_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_4.l suffix2239 = some suffix2240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_4.l ([2533276998143309498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2240
  | decide +kernel

theorem ok_root_9_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_4.r suffix2240 = some suffix2252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_4.r ([0, 5, 5, 5, 1290873440390813802, 5, 2038048714689344946, 665527997389789394, 5, 1542573951458580890, 2082583745817909194, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2252
  | decide +kernel

theorem ok_root_9_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_4.l suffix2252 = some suffix2252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2252
  | decide +kernel

theorem ok_root_9_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_4.r suffix2252 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_4.r ([0, 2812139991071716158, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_9_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_8 T2_8 T3_9 T4_0 T5_4 suffix1661 = some suffix2255 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_9 T4_0 T5_4 suffix1662 = some suffix2255
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1688)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
