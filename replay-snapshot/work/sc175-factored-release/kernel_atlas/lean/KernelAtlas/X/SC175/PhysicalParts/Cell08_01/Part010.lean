import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_9.l suffix10662 = some suffix10816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_9.l ([0, 2586103375850380590, 2549529513239256518, 2720181896066932198, 2865221265734507606, 0, 5, 5, 551, 5, 5, 551, 5, 551, 551, 551, 5, 551, 3170946461818952798, 551, 551, 3387788167238130234, 3342241740366027602, 551, 551, 3510040863071803642, 551, 551, 551, 551, 3045408583140252798, 3055256379552963314, 0, 551, 551, 3599514498592938298, 5, 551, 551, 3653526924967287066, 3572074914947013170, 551, 551, 551, 551, 299, 299, 551, 551, 551, 551, 551, 3396223389013121850, 551, 551, 551, 3450222638427806498, 551, 551, 551, 551, 551, 551, 551, 551, 3080839465069976822, 3154010296377416410, 3207389001040272330, 1442241597722533886, 1279681183051915262, 1891519199517319038, 2018157919635390462, 0, 2486725013814648558, 551, 551, 3018352346087300126, 3044643439422479678, 551, 551, 3208528557768710762, 551, 551, 551, 551, 551, 1838505802794024958, 551, 551, 551, 551, 551, 2261518004393492478, 2469903171556744726, 0, 551, 551, 551, 3107605933404986654, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 1883286970084827134, 2314857641832628094, 551, 551, 551, 2359893706767171326, 551, 551, 551, 551, 551, 551, 551, 551, 0, 2612094848220192198, 1, 2972383179060886814, 551, 2585073095887715686, 2999404793963076854, 551, 2666137983669460350, 551, 2999404716745940198, 551, 551, 551, 3008411915967184070, 1972583254549876470, 1, 2476986859306950166, 551, 1, 551, 551, 551, 551, 2567058757448998318, 2469428345893510606, 2765464697535733526] ++ tail) = some tail from by
      intro tail
      rfl) suffix10816
  | decide +kernel

theorem ok_root_2_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_9.r suffix10816 = some suffix10819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.l T3_2.r T4_10.r T5_9.r ([0, 3044440738697149726, 2422943509101141590] ++ tail) = some tail from by
      intro tail
      rfl) suffix10819
  | decide +kernel

theorem ok_root_2_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_9.l suffix10819 = some suffix10994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_9.l ([0, 2706659662086826922, 3065772676595031374, 3246275568848608058, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 2048997974495272958, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 0, 2881619385208807066, 3582361682954951042, 5, 551, 535, 551, 5, 4106824797609342082, 4042802160616871666, 551, 535, 551, 3970208314423252722, 2949636393318258890, 3055870804756536646, 3628836487312709650, 551, 535, 551, 2772675405252276222, 3012836089755411882, 3575794761959290874, 551, 535, 551, 3394831576696229886, 0, 535, 535, 5, 535, 535, 535, 5, 535, 535, 2844306157303500798, 535, 535, 3654454452615649722, 3066947949731465210, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 2508502458832561370, 535, 535, 535, 535, 535, 535, 535, 535, 535, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 3913624988267506526, 4196587033860250010, 1337415163257187486, 1512963486007226366, 1935158402629427198, 0, 1238486831355136586, 551, 2074867589260058622, 551, 2335382876335693822, 551, 535, 551, 2823412132032587978, 108038464406026994, 124825362457312710, 1134903803862587378, 513405999134988978, 0, 535, 2387723548656926718, 535, 3146197565695860470, 1905018618923444402, 2183344225958644202, 2499459860045842730, 2949853594697460798] ++ tail) = some tail from by
      intro tail
      rfl) suffix10994
  | decide +kernel

theorem ok_root_2_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_9.r suffix10994 = some suffix10999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_10.l T5_9.r ([0, 2992184563483086190, 3460296763603164422, 3236522434535926290, 4087492881504279338] ++ tail) = some tail from by
      intro tail
      rfl) suffix10999
  | decide +kernel

theorem ok_root_2_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_9.l suffix10999 = some suffix11007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_9.l ([0, 3317511617398184474, 3316807436962110178, 3755165605695813674, 3754448231258397042, 2516552163435191390, 2902836480948838118, 2841030852385048898] ++ tail) = some tail from by
      intro tail
      rfl) suffix11007
  | decide +kernel

theorem ok_root_2_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_9.r suffix11007 = some suffix11008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.l T4_10.r T5_9.r ([3474995171416874038] ++ tail) = some tail from by
      intro tail
      rfl) suffix11008
  | decide +kernel

theorem ok_root_2_10_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l suffix11009 = some suffix11042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l ([0, 299, 535, 535, 535, 299, 299, 299, 299, 535, 535, 535, 535, 299, 299, 299, 299, 535, 535, 535, 535, 299, 299, 299, 299, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11042
  | decide +kernel

theorem ok_root_2_10_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r suffix11042 = some suffix11075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r ([0, 535, 535, 535, 535, 299, 535, 299, 535, 535, 535, 535, 535, 299, 535, 299, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11075
  | decide +kernel

theorem ok_root_2_10_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l suffix11075 = some suffix11108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l ([0, 551, 535, 551, 551, 299, 299, 551, 551, 535, 535, 551, 551, 299, 299, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 535, 535, 551, 551, 535, 535, 551, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11108
  | decide +kernel

theorem ok_root_2_10_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r suffix11108 = some suffix11141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r ([0, 535, 535, 3536424195133020722, 5, 299, 535, 551, 535, 535, 535, 535, 535, 299, 535, 535, 535, 535, 535, 551, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11141
  | decide +kernel

theorem ok_root_2_10_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l suffix11141 = some suffix11174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix11174
  | decide +kernel

theorem ok_root_2_10_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r suffix11174 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 535, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_2_10_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l suffix11207 = some suffix11240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix11240
  | decide +kernel

theorem ok_root_2_10_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r suffix11240 = some suffix11273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 535, 299, 299, 299, 299, 299, 299, 299, 535, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix11273
  | decide +kernel

theorem ok_root_2_10_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l suffix11273 = some suffix11306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11306
  | decide +kernel

theorem ok_root_2_10_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r suffix11306 = some suffix11339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11339
  | decide +kernel

theorem ok_root_2_10_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l suffix11339 = some suffix11372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l ([0, 535, 535, 551, 551, 535, 535, 551, 535, 3683784980109517286, 535, 3935652750088553086, 4376917793158206126, 551, 535, 551, 551, 535, 535, 551, 535, 535, 535, 551, 535, 551, 535, 551, 3692598699677254510, 535, 535, 551, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11372
  | decide +kernel

theorem ok_root_2_10_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r suffix11372 = some suffix11405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11405
  | decide +kernel

theorem ok_root_2_10_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l suffix11405 = some suffix11438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l ([0, 299, 299, 299, 299, 299, 299, 299, 299, 535, 535, 535, 535, 299, 299, 299, 299, 535, 299, 299, 299, 299, 299, 299, 299, 535, 535, 535, 535, 327, 327, 327, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix11438
  | decide +kernel

theorem ok_root_2_10_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r suffix11438 = some suffix11471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r ([0, 299, 535, 299, 299, 299, 299, 299, 299, 535, 535, 535, 535, 299, 327, 299, 299, 535, 535, 299, 535, 299, 299, 299, 299, 535, 535, 535, 535, 327, 327, 299, 327] ++ tail) = some tail from by
      intro tail
      rfl) suffix11471
  | decide +kernel

theorem ok_root_2_10_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l suffix11471 = some suffix11504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l ([0, 299, 299, 551, 299, 299, 299, 299, 299, 551, 535, 551, 551, 299, 299, 551, 299, 535, 299, 551, 535, 299, 299, 299, 299, 551, 535, 551, 535, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix11504
  | decide +kernel

theorem ok_root_2_10_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r suffix11504 = some suffix11537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r ([0, 299, 299, 299, 535, 299, 299, 299, 299, 535, 535, 535, 535, 299, 299, 299, 299, 299, 535, 535, 535, 299, 299, 299, 299, 535, 535, 535, 535, 299, 299, 299, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11537
  | decide +kernel

theorem ok_root_2_10_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l suffix11537 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 551, 535, 551, 535, 551, 535, 551, 535, 535, 535, 551, 535, 535, 535, 551, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_2_10_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r suffix11570 = some suffix11600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.l.r ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11600
  | decide +kernel

theorem ok_root_2_10_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l suffix11600 = some suffix11633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.l ([0, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix11633
  | decide +kernel

theorem ok_root_2_10_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r suffix11633 = some suffix11664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.l.r ([0, 535, 535, 551, 2350885408734977942, 535, 535, 551, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 2092204864843399166, 535, 535, 551, 1414496467088723966, 535, 535, 551, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11664
  | decide +kernel

theorem ok_root_2_10_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l suffix11664 = some suffix11697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.l ([0, 535, 535, 551, 299, 299, 299, 299, 299, 535, 535, 535, 535, 299, 299, 299, 299, 551, 535, 551, 535, 551, 551, 551, 551, 551, 535, 551, 535, 551, 535, 551, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11697
  | decide +kernel

theorem ok_root_2_10_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r suffix11697 = some suffix11730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.l.r ([0, 535, 535, 535, 535, 299, 535, 299, 299, 535, 535, 535, 535, 299, 535, 299, 299, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11730
  | decide +kernel

theorem ok_root_2_10_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l suffix11730 = some suffix11763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.l ([0, 551, 535, 551, 551, 299, 299, 551, 299, 551, 535, 551, 551, 299, 299, 551, 299, 551, 551, 551, 551, 551, 551, 551, 551, 551, 535, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix11763
  | decide +kernel

theorem ok_root_2_10_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r suffix11763 = some suffix11796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.l.r ([0, 535, 535, 551, 535, 299, 299, 299, 551, 535, 535, 535, 535, 299, 299, 299, 299, 535, 535, 551, 551, 551, 535, 551, 551, 535, 535, 535, 535, 535, 535, 551, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11796
  | decide +kernel

theorem ok_root_2_10_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l suffix11796 = some suffix11826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 551, 535, 535, 535, 535, 535, 535, 535, 535, 551, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11826
  | decide +kernel

theorem ok_root_2_10_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r suffix11826 = some suffix11853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.l.r ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11853
  | decide +kernel

theorem ok_root_2_10_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l suffix11853 = some suffix11884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.l ([0, 551, 535, 551, 551, 535, 535, 551, 535, 551, 535, 551, 551, 551, 535, 551, 535, 551, 535, 551, 551, 551, 535, 551, 551, 535, 2337365741426976098, 551, 535, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix11884
  | decide +kernel

theorem ok_root_2_10_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r suffix11884 = some suffix11916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.l.r ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11916
  | decide +kernel

theorem ok_root_2_10_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l suffix11916 = some suffix11949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.l ([0, 535, 535, 535, 535, 535, 535, 551, 299, 535, 535, 535, 535, 551, 535, 551, 535, 535, 535, 551, 535, 551, 535, 551, 535, 1202457626944672970, 535, 551, 535, 551, 535, 551, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11949
  | decide +kernel

theorem ok_root_2_10_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r suffix11949 = some suffix11982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.l T5_9.l.r ([0, 535, 535, 535, 535, 535, 535, 299, 535, 535, 535, 535, 535, 535, 535, 327, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix11982
  | decide +kernel

theorem ok_root_2_10_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l suffix11982 = some suffix12015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.l ([0, 551, 535, 551, 535, 551, 299, 551, 551, 551, 535, 551, 535, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix12015
  | decide +kernel

theorem ok_root_2_10_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r suffix12015 = some suffix12048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_1.r.r T3_2.r.r T4_10.l.r T5_9.l.r ([0, 535, 535, 535, 535, 299, 299, 299, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12048
  | decide +kernel

theorem ok_root_2_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.l suffix11008 = some suffix12048 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_10.l T5_9.l suffix11009 = some suffix12048
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11537)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11042)
            · exact ok_root_2_10_9_b28_b0
            · exact ok_root_2_10_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
            · exact ok_root_2_10_9_b28_b2
            · exact ok_root_2_10_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11174)
            · exact ok_root_2_10_9_b28_b4
            · exact ok_root_2_10_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11240)
            · exact ok_root_2_10_9_b28_b6
            · exact ok_root_2_10_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11306)
            · exact ok_root_2_10_9_b28_b8
            · exact ok_root_2_10_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11372)
            · exact ok_root_2_10_9_b28_b10
            · exact ok_root_2_10_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11438)
            · exact ok_root_2_10_9_b28_b12
            · exact ok_root_2_10_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11504)
            · exact ok_root_2_10_9_b28_b14
            · exact ok_root_2_10_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11796)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11664)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11570)
            · exact ok_root_2_10_9_b28_b16
            · exact ok_root_2_10_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
            · exact ok_root_2_10_9_b28_b18
            · exact ok_root_2_10_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11697)
            · exact ok_root_2_10_9_b28_b20
            · exact ok_root_2_10_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11763)
            · exact ok_root_2_10_9_b28_b22
            · exact ok_root_2_10_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11826)
            · exact ok_root_2_10_9_b28_b24
            · exact ok_root_2_10_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11884)
            · exact ok_root_2_10_9_b28_b26
            · exact ok_root_2_10_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
            · exact ok_root_2_10_9_b28_b28
            · exact ok_root_2_10_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12015)
            · exact ok_root_2_10_9_b28_b30
            · exact ok_root_2_10_9_b28_b31

theorem ok_root_2_10_9_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.l suffix12049 = some suffix12071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12071
  | decide +kernel

theorem ok_root_2_10_9_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.r suffix12071 = some suffix12071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12071
  | decide +kernel

theorem ok_root_2_10_9_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.l suffix12071 = some suffix12089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.l ([0, 535, 535, 3332706436760214646, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12089
  | decide +kernel

theorem ok_root_2_10_9_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.r suffix12089 = some suffix12089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12089
  | decide +kernel

theorem ok_root_2_10_9_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.l suffix12089 = some suffix12122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.l ([0, 535, 535, 535, 535, 299, 535, 299, 535, 535, 535, 535, 535, 299, 535, 299, 535, 535, 535, 535, 535, 535, 535, 299, 535, 535, 535, 535, 535, 535, 535, 299, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12122
  | decide +kernel

theorem ok_root_2_10_9_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.r suffix12122 = some suffix12123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.r ([2621240908936023278] ++ tail) = some tail from by
      intro tail
      rfl) suffix12123
  | decide +kernel

theorem ok_root_2_10_9_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.l suffix12123 = some suffix12156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.l ([0, 535, 535, 3251606398974467182, 3044440644384111742, 299, 2675145079912307918, 299, 2972382990191623278, 535, 535, 535, 535, 299, 535, 299, 595, 535, 535, 535, 2693159478446873846, 299, 535, 595, 2648123473558158566, 535, 535, 535, 535, 299, 535, 299, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12156
  | decide +kernel

theorem ok_root_2_10_9_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.r suffix12156 = some suffix12157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.r ([3089475618858695894] ++ tail) = some tail from by
      intro tail
      rfl) suffix12157
  | decide +kernel

theorem ok_root_2_10_9_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.l suffix12157 = some suffix12179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12179
  | decide +kernel

theorem ok_root_2_10_9_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.r suffix12179 = some suffix12180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.r ([3136458081049455242] ++ tail) = some tail from by
      intro tail
      rfl) suffix12180
  | decide +kernel

theorem ok_root_2_10_9_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.l suffix12180 = some suffix12203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12203
  | decide +kernel

theorem ok_root_2_10_9_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.r suffix12203 = some suffix12204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.r ([4248144266246757510] ++ tail) = some tail from by
      intro tail
      rfl) suffix12204
  | decide +kernel

theorem ok_root_2_10_9_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.l suffix12204 = some suffix12237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 299, 535, 535, 535, 535, 535, 535, 535, 327, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12237
  | decide +kernel

theorem ok_root_2_10_9_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.r suffix12237 = some suffix12238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.l T5_9.r.r ([3090665621338090114] ++ tail) = some tail from by
      intro tail
      rfl) suffix12238
  | decide +kernel

theorem ok_root_2_10_9_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.l suffix12238 = some suffix12271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.l ([0, 535, 535, 535, 535, 299, 535, 299, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 299, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12271
  | decide +kernel

theorem ok_root_2_10_9_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.r suffix12271 = some suffix12272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_1.r.r T3_2.r.r T4_10.l.r T5_9.r.r ([4300995823761792158] ++ tail) = some tail from by
      intro tail
      rfl) suffix12272
  | decide +kernel

theorem ok_root_2_10_9_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.l suffix12272 = some suffix12273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.l ([1794174285836135686] ++ tail) = some tail from by
      intro tail
      rfl) suffix12273
  | decide +kernel

theorem ok_root_2_10_9_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.r suffix12273 = some suffix12273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.l T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12273
  | decide +kernel

theorem ok_root_2_10_9_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.l suffix12273 = some suffix12283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12283
  | decide +kernel

theorem ok_root_2_10_9_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.r suffix12283 = some suffix12283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.l T4_10.l.r T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12283
  | decide +kernel

theorem ok_root_2_10_9_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.l suffix12283 = some suffix12310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12310
  | decide +kernel

theorem ok_root_2_10_9_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.r suffix12310 = some suffix12311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.l T5_9.r.r ([1874064801507266038] ++ tail) = some tail from by
      intro tail
      rfl) suffix12311
  | decide +kernel

theorem ok_root_2_10_9_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.l suffix12311 = some suffix12342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.l ([0, 535, 535, 535, 2287835056885214630, 535, 535, 595, 2278827900538252678, 535, 535, 535, 535, 535, 535, 535, 535, 535, 1666337647118528342, 535, 535, 1693359373664677630, 1846481855459348062, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12342
  | decide +kernel

theorem ok_root_2_10_9_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.r suffix12342 = some suffix12343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.l T3_2.r.r T4_10.l.r T5_9.r.r ([2422942002331635334] ++ tail) = some tail from by
      intro tail
      rfl) suffix12343
  | decide +kernel

theorem ok_root_2_10_9_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.l suffix12343 = some suffix12350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.l ([0, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12350
  | decide +kernel

theorem ok_root_2_10_9_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.r suffix12350 = some suffix12350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.l T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12350
  | decide +kernel

theorem ok_root_2_10_9_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.l suffix12350 = some suffix12366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.l ([0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] ++ tail) = some tail from by
      intro tail
      rfl) suffix12366
  | decide +kernel

theorem ok_root_2_10_9_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.r suffix12366 = some suffix12367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_1.r.r T3_2.r.l T4_10.l.r T5_9.r.r ([3010137388998028478] ++ tail) = some tail from by
      intro tail
      rfl) suffix12367
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
