import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_03.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_7.r suffix7485 = some suffix7486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_7.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7486
  | decide +kernel

theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_7.l suffix7486 = some suffix7604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_7.l ([0, 36862445874796890, 9, 4761597686831846, 609135733913127446, 9, 21, 4554318865390814, 1026827419470444914, 21, 604095409403513162, 0, 263, 263, 263, 263, 263, 689730829583168750, 21, 1624375091115589966, 5061068153206970, 617000853583590978, 21, 5051542679750178, 0, 263, 263, 263, 263, 263, 263, 263, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 263, 9, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 9, 6581036514125842, 0, 9, 0, 263, 263, 263, 263, 263, 263, 263, 263, 1107, 1107, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 17, 0, 21, 21, 1107, 1107, 0, 419791099942635318, 1107] ++ tail) = some tail from by
      intro tail
      rfl) suffix7604
  | decide +kernel

theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_7.r suffix7604 = some suffix7609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_7.r ([0, 9, 9, 4282930017952146006, 3860835131911802886] ++ tail) = some tail from by
      intro tail
      rfl) suffix7609
  | decide +kernel

theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_7.l suffix7609 = some suffix7612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_7.l ([0, 21, 773972630678500714] ++ tail) = some tail from by
      intro tail
      rfl) suffix7612
  | decide +kernel

theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_7.r suffix7612 = some suffix7613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_7.r ([2082686463962509694] ++ tail) = some tail from by
      intro tail
      rfl) suffix7613
  | decide +kernel

theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_7.l suffix7613 = some suffix7618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_7.l ([0, 1687381797488892394, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7618
  | decide +kernel

theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_7.r suffix7618 = some suffix7619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_7.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7619
  | decide +kernel

theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_7.l suffix7619 = some suffix7619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7619
  | decide +kernel

theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_7.r suffix7619 = some suffix7619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7619
  | decide +kernel

theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_7.l suffix7619 = some suffix7828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_7.l ([0, 1551474518952779134, 9, 757143008467545362, 1522614306416568834, 340630320904929278, 1090769659930143214, 1884362951092084198, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 9, 9, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 431716858321726434, 9, 0, 263, 263, 263, 263, 263, 263, 1107, 1107, 263, 263, 1015977145740042030, 9, 263, 263, 979676124789350358, 1107, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 263, 9, 263, 1107, 263, 9, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 9, 21, 1107, 21, 1052076011081965334, 21, 263, 21, 1107, 1107, 21, 1107, 8282650372898766, 1007790865999215950, 639146117502659590, 1107, 1107, 21, 8616322205056646, 0, 9, 9, 9, 1107, 1067768430728464226, 208117029783668954, 9, 9, 9, 1107, 9, 622645845601306970, 9, 1912008067185122414, 9, 1345613124984421274, 9, 0, 1740494019185614326, 9, 9, 9, 1722268832065658470, 2226355271024778574, 1290389134451416838, 1902535524707474854, 1875426257823342070, 9, 263, 263, 263, 263, 263, 263, 859, 263, 1902658541211098494, 9, 1515893807265095166, 9, 1857376649213910542, 2406481483704310998, 1443537669706489502, 2109727221177392406, 0, 9, 9, 263, 263, 263, 9, 263, 263, 263, 9, 9, 9, 3027555951365331818, 9, 9, 9, 0, 350467965214269422, 9, 467047829521784830, 1263859104992992870, 21, 305800700808617798, 944679173174075078, 9, 854234046291517326, 1651045441803918742, 1025945752888835606, 0, 9, 2488266170239810250, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7828
  | decide +kernel

theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_7.r suffix7828 = some suffix7835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_7.r ([0, 9, 9, 4472080816299230126, 4329173489285849182, 4409320314921616778, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7835
  | decide +kernel

theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_7.l suffix7835 = some suffix7840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_7.l ([0, 21, 1534649959354795818, 368745421605432582, 2029795229797763098] ++ tail) = some tail from by
      intro tail
      rfl) suffix7840
  | decide +kernel

theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_7.r suffix7840 = some suffix7842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_7.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7842
  | decide +kernel

theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_7.l suffix7842 = some suffix7907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_7.l ([0, 1193195026392956934, 6832871649121070, 690729164666351982, 2012559311978701214, 9, 0, 263, 9, 263, 263, 263, 9, 263, 263, 263, 263, 263, 263, 21, 2984879408112681046, 263, 263, 21, 21, 263, 9, 263, 263, 263, 263, 0, 263, 263, 9, 263, 9, 263, 9, 9, 1089673205698569250, 2894644748124991494, 1859060472909205510, 1, 2660682399933853702, 0, 21, 263, 263, 2327855239328289278, 3218939199632855046, 263, 263, 21, 2804999305251147846, 2291695581787058318, 1, 2688099374637633542, 2471962154366791686, 3164703185079578630, 21, 2948921399751266310, 1123743042599088134, 1832819963064938502, 3065588637643280390] ++ tail) = some tail from by
      intro tail
      rfl) suffix7907
  | decide +kernel

theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_7.r suffix7907 = some suffix7910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_7.r ([0, 9, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7910
  | decide +kernel

theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_7.l suffix7910 = some suffix7911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_7.l ([513045637486882910] ++ tail) = some tail from by
      intro tail
      rfl) suffix7911
  | decide +kernel

theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_7.r suffix7911 = some suffix7912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_7.r ([2876094655155515398] ++ tail) = some tail from by
      intro tail
      rfl) suffix7912
  | decide +kernel

theorem ok_root_2_4_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix7913 = some suffix7924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix7924
  | decide +kernel

theorem ok_root_2_4_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix7924 = some suffix7925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.r ([234845921232130314] ++ tail) = some tail from by
      intro tail
      rfl) suffix7925
  | decide +kernel

theorem ok_root_2_4_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix7925 = some suffix7926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7926
  | decide +kernel

theorem ok_root_2_4_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix7926 = some suffix7927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.r ([6098149030449714] ++ tail) = some tail from by
      intro tail
      rfl) suffix7927
  | decide +kernel

theorem ok_root_2_4_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix7927 = some suffix7934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix7934
  | decide +kernel

theorem ok_root_2_4_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix7934 = some suffix7935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.r ([490992980946056038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7935
  | decide +kernel

theorem ok_root_2_4_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix7935 = some suffix7936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7936
  | decide +kernel

theorem ok_root_2_4_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix7936 = some suffix7937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.r ([334355523627381846] ++ tail) = some tail from by
      intro tail
      rfl) suffix7937
  | decide +kernel

theorem ok_root_2_4_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix7937 = some suffix7970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix7970
  | decide +kernel

theorem ok_root_2_4_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix7970 = some suffix8000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8000
  | decide +kernel

theorem ok_root_2_4_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix8000 = some suffix8012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.l ([0, 21, 21, 21, 263, 263, 21, 21, 21, 263, 263, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8012
  | decide +kernel

theorem ok_root_2_4_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix8012 = some suffix8021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.r ([0, 109504782531114046, 9, 263, 9, 2669619315488927750, 2903823410628030670, 263, 3416482492020191238] ++ tail) = some tail from by
      intro tail
      rfl) suffix8021
  | decide +kernel

theorem ok_root_2_4_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix8021 = some suffix8054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8054
  | decide +kernel

theorem ok_root_2_4_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix8054 = some suffix8081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8081
  | decide +kernel

theorem ok_root_2_4_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix8081 = some suffix8101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.l ([0, 21, 1107, 263, 263, 21, 263, 263, 1107, 21, 263, 21, 21, 263, 263, 21, 263, 263, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8101
  | decide +kernel

theorem ok_root_2_4_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix8101 = some suffix8120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.r ([0, 5460470831904010, 86173712021190170, 263, 811476921743803538, 21, 263, 522512381058741494, 21, 176918476839973850, 370292017307055374, 263, 263, 2048746617061765374, 3029577432357834758, 263, 263, 240126715748152738, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8120
  | decide +kernel

theorem ok_root_2_4_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix8120 = some suffix8121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.l ([6574120170922542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8121
  | decide +kernel

theorem ok_root_2_4_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix8121 = some suffix8122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.r ([649876469798920198] ++ tail) = some tail from by
      intro tail
      rfl) suffix8122
  | decide +kernel

theorem ok_root_2_4_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix8122 = some suffix8122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8122
  | decide +kernel

theorem ok_root_2_4_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix8122 = some suffix8122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8122
  | decide +kernel

theorem ok_root_2_4_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix8122 = some suffix8123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.l ([1371868607968965754] ++ tail) = some tail from by
      intro tail
      rfl) suffix8123
  | decide +kernel

theorem ok_root_2_4_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix8123 = some suffix8124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.r ([3145476887317188614] ++ tail) = some tail from by
      intro tail
      rfl) suffix8124
  | decide +kernel

theorem ok_root_2_4_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix8124 = some suffix8125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8125
  | decide +kernel

theorem ok_root_2_4_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix8125 = some suffix8125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8125
  | decide +kernel

theorem ok_root_2_4_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix8125 = some suffix8156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 21, 263, 263, 263, 1805702311293481406, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8156
  | decide +kernel

theorem ok_root_2_4_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix8156 = some suffix8178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.r ([0, 263, 3164509902835576838, 263, 263, 263, 263, 263, 1, 263, 263, 263, 263, 1, 263, 263, 1, 1, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8178
  | decide +kernel

theorem ok_root_2_4_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix8178 = some suffix8179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.l ([1116757276426760646] ++ tail) = some tail from by
      intro tail
      rfl) suffix8179
  | decide +kernel

theorem ok_root_2_4_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix8179 = some suffix8184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.r ([0, 3011857325300879366, 263, 3326489878689411078, 2966659253420150790] ++ tail) = some tail from by
      intro tail
      rfl) suffix8184
  | decide +kernel

theorem ok_root_2_4_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix8184 = some suffix8217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1498259063014389338, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8217
  | decide +kernel

theorem ok_root_2_4_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix8217 = some suffix8240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8240
  | decide +kernel

theorem ok_root_2_4_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix8240 = some suffix8259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.l ([0, 21, 21, 21, 5, 263, 263, 21, 21, 263, 263, 21, 5, 21, 263, 21, 263, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8259
  | decide +kernel

theorem ok_root_2_4_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix8259 = some suffix8273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.r ([0, 5, 263, 263, 2345632880912232670, 263, 263, 5, 5, 263, 3263360769487179782, 263, 263, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8273
  | decide +kernel

theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_7.l suffix7912 = some suffix8273 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.r T4_4.l T5_7.l suffix7913 = some suffix8273
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8120)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7924)
            · exact ok_root_2_4_7_b20_b0
            · exact ok_root_2_4_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_2_4_7_b20_b2
            · exact ok_root_2_4_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_2_4_7_b20_b4
            · exact ok_root_2_4_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
            · exact ok_root_2_4_7_b20_b6
            · exact ok_root_2_4_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_2_4_7_b20_b8
            · exact ok_root_2_4_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8012)
            · exact ok_root_2_4_7_b20_b10
            · exact ok_root_2_4_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8054)
            · exact ok_root_2_4_7_b20_b12
            · exact ok_root_2_4_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
            · exact ok_root_2_4_7_b20_b14
            · exact ok_root_2_4_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8125)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8121)
            · exact ok_root_2_4_7_b20_b16
            · exact ok_root_2_4_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
            · exact ok_root_2_4_7_b20_b18
            · exact ok_root_2_4_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
            · exact ok_root_2_4_7_b20_b20
            · exact ok_root_2_4_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8125)
            · exact ok_root_2_4_7_b20_b22
            · exact ok_root_2_4_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
            · exact ok_root_2_4_7_b20_b24
            · exact ok_root_2_4_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
            · exact ok_root_2_4_7_b20_b26
            · exact ok_root_2_4_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8217)
            · exact ok_root_2_4_7_b20_b28
            · exact ok_root_2_4_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
            · exact ok_root_2_4_7_b20_b30
            · exact ok_root_2_4_7_b20_b31

theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_7.r suffix8273 = some suffix8282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_7.r ([0, 3807223382570622982, 3465617725558255622, 4085686272636612614, 1121820856142475866, 3573458474080792582, 3389232680967335942, 3717143082751553542, 3415999578186944518] ++ tail) = some tail from by
      intro tail
      rfl) suffix8282
  | decide +kernel

theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_7.l suffix8282 = some suffix8288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_7.l ([0, 2021381766433411550, 21, 1552990336198898262, 21, 2156235706622538038] ++ tail) = some tail from by
      intro tail
      rfl) suffix8288
  | decide +kernel

theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_7.r suffix8288 = some suffix8291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_7.r ([0, 3047160985652293638, 3101274888858144774] ++ tail) = some tail from by
      intro tail
      rfl) suffix8291
  | decide +kernel

theorem ok_root_2_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_7.l suffix8291 = some suffix8360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_7.l ([0, 2534563426292835182, 9, 0, 263, 9, 263, 263, 263, 263, 9, 263, 263, 9, 9, 2219425801284150626, 9, 263, 263, 263, 263, 9, 9, 263, 263, 1976310586151003794, 9, 3637140690097922054, 1868250583398737218, 9, 2606405516151858578, 9, 2318302682812671466, 9, 3020987369893339182, 1, 0, 2525740944270803710, 3290926270538211502, 263, 263, 2003640046622491614, 2894860191800496502, 2669662618450887598, 9, 263, 263, 2255568947076736114, 2975766655565267534, 2823040091997622486, 1, 2688134473177468934, 3290812461845090310, 2345957598424388006, 3084029079661719558, 2903902575343387086, 1, 219, 3425946530026237958, 2525828904903553670, 3164988208403591342, 3461562426085851142, 2390703324122911270, 3290829702305058822, 3137865455866946006, 3029827443388735982, 3655331052738478086, 2696622643388072806, 3371850326225166606] ++ tail) = some tail from by
      intro tail
      rfl) suffix8360
  | decide +kernel

theorem ok_root_2_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_7.r suffix8360 = some suffix8364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_7.r ([0, 9, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8364
  | decide +kernel

theorem ok_root_2_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_7.l suffix8364 = some suffix8365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_7.l ([2390223937183122366] ++ tail) = some tail from by
      intro tail
      rfl) suffix8365
  | decide +kernel

theorem ok_root_2_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_7.r suffix8365 = some suffix8366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_7.r ([3389662414645776462] ++ tail) = some tail from by
      intro tail
      rfl) suffix8366
  | decide +kernel

theorem ok_root_2_4_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l suffix8367 = some suffix8400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8400
  | decide +kernel

theorem ok_root_2_4_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r suffix8400 = some suffix8431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8431
  | decide +kernel

theorem ok_root_2_4_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l suffix8431 = some suffix8454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l ([0, 21, 9, 263, 263, 21, 1107432517559405010, 9, 263, 263, 1544096963301926898, 21, 263, 263, 263, 21, 21, 1409182488326203282, 2345447425812276466, 263, 263, 21, 1778319327979087354] ++ tail) = some tail from by
      intro tail
      rfl) suffix8454
  | decide +kernel

theorem ok_root_2_4_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r suffix8454 = some suffix8475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r ([0, 9, 263, 9, 9, 9, 263, 9, 9, 9, 9, 263, 263, 2462628976748634822, 9, 9, 9, 263, 263, 2606559447067804550, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8475
  | decide +kernel

theorem ok_root_2_4_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l suffix8475 = some suffix8508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8508
  | decide +kernel

theorem ok_root_2_4_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r suffix8508 = some suffix8541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8541
  | decide +kernel

theorem ok_root_2_4_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l suffix8541 = some suffix8574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l ([0, 263, 263, 21, 21, 263, 263, 1107, 1107, 263, 263, 21, 954433275321764186, 263, 263, 859, 1107, 263, 263, 21, 21, 263, 263, 859, 1107, 263, 263, 859, 859, 263, 263, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix8574
  | decide +kernel

theorem ok_root_2_4_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r suffix8574 = some suffix8607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r ([0, 263, 263, 1985335377374348474, 9, 263, 263, 1107, 640339637687772678, 263, 263, 2228283466932454810, 9, 263, 263, 1107, 1107, 263, 263, 2255700888108028430, 3200713857873383430, 263, 263, 1107, 1107, 263, 263, 2462576200253268806, 3371823938038509638, 263, 263, 263, 1107] ++ tail) = some tail from by
      intro tail
      rfl) suffix8607
  | decide +kernel

theorem ok_root_2_4_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l suffix8607 = some suffix8638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l ([0, 263, 263, 9, 263, 263, 263, 263, 263, 9, 9, 263, 263, 859, 9, 263, 263, 263, 263, 263, 263, 263, 263, 2498222368280762394, 9, 2210242680352892858, 9, 219, 263, 859, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8638
  | decide +kernel

theorem ok_root_2_4_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r suffix8638 = some suffix8659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 9, 263, 263, 263, 9, 263, 263, 263, 263, 9, 9, 263, 263, 263, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8659
  | decide +kernel

theorem ok_root_2_4_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l suffix8659 = some suffix8660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l ([1841070656026748802] ++ tail) = some tail from by
      intro tail
      rfl) suffix8660
  | decide +kernel

theorem ok_root_2_4_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r suffix8660 = some suffix8661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r ([3074445625436578686] ++ tail) = some tail from by
      intro tail
      rfl) suffix8661
  | decide +kernel

theorem ok_root_2_4_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l suffix8661 = some suffix8694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 859, 263, 263, 263, 859, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8694
  | decide +kernel

theorem ok_root_2_4_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r suffix8694 = some suffix8727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 9, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8727
  | decide +kernel

theorem ok_root_2_4_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l suffix8727 = some suffix8760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l ([0, 859, 263, 859, 1399964183224150378, 859, 263, 859, 859, 859, 859, 859, 9, 859, 859, 859, 859, 263, 263, 859, 859, 263, 263, 859, 859, 859, 859, 859, 859, 859, 263, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix8760
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
