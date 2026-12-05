import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_09.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_1_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_10.l suffix4005 = some suffix4005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4005
  | decide +kernel

theorem ok_root_8_1_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_10.r suffix4005 = some suffix4006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_10.r ([1069319034584012666] ++ tail) = some tail from by
      intro tail
      rfl) suffix4006
  | decide +kernel

theorem ok_root_8_1_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_10.l suffix4006 = some suffix4007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_10.l ([889298196807525794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4007
  | decide +kernel

theorem ok_root_8_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_10.r suffix4007 = some suffix4092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_10.r ([0, 952797191621912090, 1299644731103732914, 1088397762499117646, 1480360351615655942, 367355628493784986, 664663572024247898, 466971382791947238, 0, 179369927626429214, 287843346776629254, 423047663765565446, 1, 8162712887473202, 1163, 8866212134793302, 855260702273019910, 98076435688576378, 206321156302644242, 216040642374889478, 7925183789561426, 8109961780471066, 8444025020044166, 8804664951542078, 556937821996238378, 1163, 368582684949828110, 873082144880263174, 349754646976300778, 1163, 143385111386854142, 1163, 13, 538958607590508226, 260276391294661786, 359584281507189430, 223645061249669162, 1163, 71098818657637730, 134377911851201454, 935600830107189990, 205577885092636722, 269169240435131530, 13, 1857202678994823218, 13, 1938777646651221034, 1069063948887353906, 1384245553703421830, 1114557342777870170, 0, 934518910514006282, 1857616095929136062, 1563, 1563, 923, 923, 923, 923, 13, 13, 13, 1563, 13, 1163, 421777056750843842, 529933816409519826, 923, 923, 923, 923, 923, 923, 923, 923, 13, 1563, 1563, 13, 1078115128422263862, 13, 923, 13, 871380553756994186, 889852349904258986] ++ tail) = some tail from by
      intro tail
      rfl) suffix4092
  | decide +kernel

theorem ok_root_8_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_10.l suffix4092 = some suffix4092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4092
  | decide +kernel

theorem ok_root_8_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_10.r suffix4092 = some suffix4093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_10.r ([6477778370206186] ++ tail) = some tail from by
      intro tail
      rfl) suffix4093
  | decide +kernel

theorem ok_root_8_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_10.l suffix4093 = some suffix4094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_10.l ([6723950098614562] ++ tail) = some tail from by
      intro tail
      rfl) suffix4094
  | decide +kernel

theorem ok_root_8_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_10.r suffix4094 = some suffix4222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_10.r ([0, 7058578978154762, 6442560225732458, 7586388213392882, 0, 8012990268884322, 1163, 8646129261318662, 1163, 21, 1163, 8461265144828774, 1163, 21, 1163, 8285549207803042, 8575786001822438, 1163, 8390913324753970, 923, 923, 923, 923, 923, 923, 923, 923, 34493876942035130, 1163, 7969138736297522, 1163, 21, 1163, 7876633688823530, 1163, 7058054791309786, 21, 0, 1163, 8716008346026566, 21, 1163, 7960016376960530, 923, 1379, 21, 6511659269969578, 1163, 1163, 7357499684366706, 7832489353135794, 21, 519589610194127762, 410975453251082694, 538105386751944938, 0, 923, 923, 923, 923, 923, 923, 923, 923, 385246881893022346, 1163, 241633071689562194, 923, 205120489059719922, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 6152770182335710, 5924156866858438, 6671714596571794, 0, 923, 923, 923, 923, 923, 923, 923, 923, 21, 1163, 7428178688317754, 923, 21, 21, 7436785719122250, 923, 923, 923, 923, 923, 923, 843, 843, 923, 923, 923, 923, 21, 923, 923, 923, 258917392923356130, 52191615985334778, 241395576390175042, 6741833117715582, 7172782166583930] ++ tail) = some tail from by
      intro tail
      rfl) suffix4222
  | decide +kernel

theorem ok_root_8_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_10.l suffix4222 = some suffix4223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_10.l ([2630110417500178682] ++ tail) = some tail from by
      intro tail
      rfl) suffix4223
  | decide +kernel

theorem ok_root_8_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_10.r suffix4223 = some suffix4224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_10.r ([2801247546027960498] ++ tail) = some tail from by
      intro tail
      rfl) suffix4224
  | decide +kernel

theorem ok_root_8_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_10.l suffix4224 = some suffix4229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_10.l ([0, 2792381300354746466, 2576067660594186674, 13, 1973315506480917074] ++ tail) = some tail from by
      intro tail
      rfl) suffix4229
  | decide +kernel

theorem ok_root_8_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_10.r suffix4229 = some suffix4326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_10.r ([0, 3035434452099844626, 3431750926747904394, 3242600387770787618, 3787535529879963050, 17, 3269621001103403642, 3017420045750872234, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 2576349254475844338, 3035514105498290866, 2612809060861904930, 3135041899042358994, 2323918977000025158, 2801247468198177778, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 17, 3395721705227160170, 3305650618443549306, 2765218680955005938, 3134513540671572858] ++ tail) = some tail from by
      intro tail
      rfl) suffix4326
  | decide +kernel

theorem ok_root_8_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_10.l suffix4326 = some suffix4326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4326
  | decide +kernel

theorem ok_root_8_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_10.r suffix4326 = some suffix4327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_10.r ([2431951741695871442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4327
  | decide +kernel

theorem ok_root_8_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_10.l suffix4327 = some suffix4328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_10.l ([2395923040213813578] ++ tail) = some tail from by
      intro tail
      rfl) suffix4328
  | decide +kernel

theorem ok_root_8_1_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_10.r suffix4328 = some suffix4481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_10.r ([0, 17, 17, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 17, 17, 0, 923, 923, 843, 923, 843, 843, 923, 2044642800496020798, 2540038320829344990, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 17, 2305850779848215974, 0, 923, 923, 843, 843, 923, 923, 843, 923, 923, 843, 0, 843, 923, 843, 843, 843, 843, 843, 843, 923, 923, 843, 843, 843, 843, 843, 843, 923, 843, 843, 843, 843, 923, 923, 843, 843, 843, 843, 843, 843, 17, 17, 2567060074205359270, 2954369263741283398, 17, 2783232181825277174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4481
  | decide +kernel

theorem ok_root_8_1_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_10.l suffix4481 = some suffix4481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4481
  | decide +kernel

theorem ok_root_8_1_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_10.r suffix4481 = some suffix4482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_10.r ([2261800864084462026] ++ tail) = some tail from by
      intro tail
      rfl) suffix4482
  | decide +kernel

theorem ok_root_8_1_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_10.l suffix4482 = some suffix4483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_10.l ([2153547452430600474] ++ tail) = some tail from by
      intro tail
      rfl) suffix4483
  | decide +kernel

theorem ok_root_8_1_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_10.r suffix4483 = some suffix4519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_10.r ([0, 2369816989677062922, 13, 2406246009813035034, 13, 2063422681459682414, 1712682871750314562, 0, 923, 923, 923, 923, 923, 923, 923, 923, 13, 1563, 13, 923, 923, 923, 13, 13, 13, 923, 923, 923, 923, 923, 13, 13, 13, 923, 1479041048349370978, 2612448420054101126] ++ tail) = some tail from by
      intro tail
      rfl) suffix4519
  | decide +kernel

theorem ok_root_8_1_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_10.l suffix4519 = some suffix4519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4519
  | decide +kernel

theorem ok_root_8_1_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_10.r suffix4519 = some suffix4520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_10.r ([1297458901371853838] ++ tail) = some tail from by
      intro tail
      rfl) suffix4520
  | decide +kernel

theorem ok_root_8_1_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_10.l suffix4520 = some suffix4521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_10.l ([1040938442672901174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4521
  | decide +kernel

theorem ok_root_8_1_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_10.r suffix4521 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.r T4_1.r T5_10.r ([0, 1306861925503225214, 1648889205736312326, 1289274138192628642, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1139709769177862142, 807283425182510382, 0, 923, 923, 923, 923, 843, 843, 843, 843, 923, 923, 923, 923, 923, 923, 923, 843, 923, 923, 923, 923, 843, 843, 843, 843, 923, 923, 923, 923, 923, 843, 843, 1032771268285140398, 988139893015522250, 474280934294474486, 384639950996630870, 1945986044798291366, 2341986151891103270, 1603536551475711742, 2017621202567827294, 1667422574286802366, 1216974650833366806] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_8_1_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_1.v).add T5_10.v) T1_6 T2_9 T3_8 T4_1 T5_10 suffix3250 = some suffix4602 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_8 T4_1 T5_10 suffix3251 = some suffix4602
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
            · exact ok_root_8_1_10_b0
            · exact ok_root_8_1_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
            · exact ok_root_8_1_10_b2
            · exact ok_root_8_1_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
            · exact ok_root_8_1_10_b4
            · exact ok_root_8_1_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3541)
            · exact ok_root_8_1_10_b6
            · exact ok_root_8_1_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
            · exact ok_root_8_1_10_b8
            · exact ok_root_8_1_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
            · exact ok_root_8_1_10_b10
            · exact ok_root_8_1_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
            · exact ok_root_8_1_10_b12
            · exact ok_root_8_1_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4094)
            · exact ok_root_8_1_10_b14
            · exact ok_root_8_1_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4223)
            · exact ok_root_8_1_10_b16
            · exact ok_root_8_1_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
            · exact ok_root_8_1_10_b18
            · exact ok_root_8_1_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_8_1_10_b20
            · exact ok_root_8_1_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4328)
            · exact ok_root_8_1_10_b22
            · exact ok_root_8_1_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
            · exact ok_root_8_1_10_b24
            · exact ok_root_8_1_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4483)
            · exact ok_root_8_1_10_b26
            · exact ok_root_8_1_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
            · exact ok_root_8_1_10_b28
            · exact ok_root_8_1_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4521)
            · exact ok_root_8_1_10_b30
            · exact ok_root_8_1_10_b31

theorem ok_root_8_1_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_11.l suffix4603 = some suffix4604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_11.l ([2361464626706273626] ++ tail) = some tail from by
      intro tail
      rfl) suffix4604
  | decide +kernel

theorem ok_root_8_1_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_11.r suffix4604 = some suffix4604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4604
  | decide +kernel

theorem ok_root_8_1_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_11.l suffix4604 = some suffix4691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_11.l ([0, 3316719226231369734, 1, 3325541149187240286, 3055993478186102790, 2632507377449545734, 2596847120244473862, 1, 2290154305824485774, 2929796333499839126, 0, 1163, 1163, 1, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 1163, 1163, 923, 1163, 923, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 1163, 2912238998190837766, 4013374568507896830, 3717134904546619398, 3851121192651978306, 4140112071259705350, 4176650148161515870, 3045730149060646354, 3226516112693850118, 3537518813207080966, 2586164607286506850, 3235117655396144914, 0, 923, 1163, 923, 1163, 923, 923, 923, 923, 923, 1163, 923, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 1163, 923, 923, 923, 923, 3717556617911202022] ++ tail) = some tail from by
      intro tail
      rfl) suffix4691
  | decide +kernel

theorem ok_root_8_1_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_11.r suffix4691 = some suffix4692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_11.r ([3074334077537398790] ++ tail) = some tail from by
      intro tail
      rfl) suffix4692
  | decide +kernel

theorem ok_root_8_1_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_11.l suffix4692 = some suffix4695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_11.l ([0, 1721847140524571154, 2432734150079667206] ++ tail) = some tail from by
      intro tail
      rfl) suffix4695
  | decide +kernel

theorem ok_root_8_1_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_11.r suffix4695 = some suffix4695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4695
  | decide +kernel

theorem ok_root_8_1_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.l suffix4696 = some suffix4697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.l ([3154236559243342858] ++ tail) = some tail from by
      intro tail
      rfl) suffix4697
  | decide +kernel

theorem ok_root_8_1_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.r suffix4697 = some suffix4697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4697
  | decide +kernel

theorem ok_root_8_1_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.l suffix4697 = some suffix4712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.l ([0, 923, 1163, 1163, 3218816569575399430, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4712
  | decide +kernel

theorem ok_root_8_1_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.r suffix4712 = some suffix4713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.r ([3754181733923115014] ++ tail) = some tail from by
      intro tail
      rfl) suffix4713
  | decide +kernel

theorem ok_root_8_1_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.l suffix4713 = some suffix4714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4714
  | decide +kernel

theorem ok_root_8_1_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.r suffix4714 = some suffix4714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4714
  | decide +kernel

theorem ok_root_8_1_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.l suffix4714 = some suffix4715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.l ([3353123641209385182] ++ tail) = some tail from by
      intro tail
      rfl) suffix4715
  | decide +kernel

theorem ok_root_8_1_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.r suffix4715 = some suffix4716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4716
  | decide +kernel

theorem ok_root_8_1_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.l suffix4716 = some suffix4733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 1163, 923, 1163, 1163, 923, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix4733
  | decide +kernel

theorem ok_root_8_1_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.r suffix4733 = some suffix4734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.r ([2704510112139048194] ++ tail) = some tail from by
      intro tail
      rfl) suffix4734
  | decide +kernel

theorem ok_root_8_1_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.l suffix4734 = some suffix4767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 1163, 923, 1163, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4767
  | decide +kernel

theorem ok_root_8_1_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.r suffix4767 = some suffix4768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.r ([2948425334644314118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4768
  | decide +kernel

theorem ok_root_8_1_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.l suffix4768 = some suffix4774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.l ([0, 1163, 923, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix4774
  | decide +kernel

theorem ok_root_8_1_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.r suffix4774 = some suffix4775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4775
  | decide +kernel

theorem ok_root_8_1_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.l suffix4775 = some suffix4802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1379, 1163, 923, 1163, 923, 923, 1163, 923, 1163, 923, 1163, 923, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix4802
  | decide +kernel

theorem ok_root_8_1_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.r suffix4802 = some suffix4803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.r ([2813289999976362606] ++ tail) = some tail from by
      intro tail
      rfl) suffix4803
  | decide +kernel

theorem ok_root_8_1_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.l suffix4803 = some suffix4804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.l ([3715845451342149714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4804
  | decide +kernel

theorem ok_root_8_1_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.r suffix4804 = some suffix4804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4804
  | decide +kernel

theorem ok_root_8_1_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.l suffix4804 = some suffix4829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4829
  | decide +kernel

theorem ok_root_8_1_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.r suffix4829 = some suffix4830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_11.l.r ([4131507890294879174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4830
  | decide +kernel

theorem ok_root_8_1_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.l suffix4830 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.l ([3616536925852138090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_8_1_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.r suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_8_1_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.l suffix4831 = some suffix4847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4847
  | decide +kernel

theorem ok_root_8_1_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.r suffix4847 = some suffix4848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_11.l.r ([4023324158350726682] ++ tail) = some tail from by
      intro tail
      rfl) suffix4848
  | decide +kernel

theorem ok_root_8_1_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.l suffix4848 = some suffix4873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 923, 923, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4873
  | decide +kernel

theorem ok_root_8_1_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.r suffix4873 = some suffix4874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_11.l.r ([3207875588396153010] ++ tail) = some tail from by
      intro tail
      rfl) suffix4874
  | decide +kernel

theorem ok_root_8_1_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.l suffix4874 = some suffix4907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4907
  | decide +kernel

theorem ok_root_8_1_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.r suffix4907 = some suffix4934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_11.l.r ([0, 1163, 923, 923, 923, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 923, 923, 923, 1163, 923, 1163, 923, 1163, 923, 1163, 923, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix4934
  | decide +kernel

theorem ok_root_8_1_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.l suffix4934 = some suffix4948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.l ([0, 923, 923, 923, 923, 923, 1163, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4948
  | decide +kernel

theorem ok_root_8_1_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.r suffix4948 = some suffix4949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_11.l.r ([3045639813458819698] ++ tail) = some tail from by
      intro tail
      rfl) suffix4949
  | decide +kernel

theorem ok_root_8_1_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.l suffix4949 = some suffix4982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 843, 923, 923, 923, 923, 923, 923, 923, 843, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix4982
  | decide +kernel

theorem ok_root_8_1_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.r suffix4982 = some suffix5002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_11.l.r ([0, 923, 1163, 1163, 923, 1163, 1163, 1163, 1163, 923, 923, 1163, 923, 923, 1163, 923, 1163, 923, 923, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5002
  | decide +kernel

theorem ok_root_8_1_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_11.l suffix4695 = some suffix5002 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.l T3_8.r T4_1.r T5_11.l suffix4696 = some suffix5002
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4716)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
            · exact ok_root_8_1_11_b6_b0
            · exact ok_root_8_1_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
            · exact ok_root_8_1_11_b6_b2
            · exact ok_root_8_1_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
            · exact ok_root_8_1_11_b6_b4
            · exact ok_root_8_1_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
            · exact ok_root_8_1_11_b6_b6
            · exact ok_root_8_1_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4733)
            · exact ok_root_8_1_11_b6_b8
            · exact ok_root_8_1_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
            · exact ok_root_8_1_11_b6_b10
            · exact ok_root_8_1_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4774)
            · exact ok_root_8_1_11_b6_b12
            · exact ok_root_8_1_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
            · exact ok_root_8_1_11_b6_b14
            · exact ok_root_8_1_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4830)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4804)
            · exact ok_root_8_1_11_b6_b16
            · exact ok_root_8_1_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_8_1_11_b6_b18
            · exact ok_root_8_1_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4831)
            · exact ok_root_8_1_11_b6_b20
            · exact ok_root_8_1_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_8_1_11_b6_b22
            · exact ok_root_8_1_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4873)
            · exact ok_root_8_1_11_b6_b24
            · exact ok_root_8_1_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4907)
            · exact ok_root_8_1_11_b6_b26
            · exact ok_root_8_1_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_1_11_b6_b28
            · exact ok_root_8_1_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4982)
            · exact ok_root_8_1_11_b6_b30
            · exact ok_root_8_1_11_b6_b31

theorem ok_root_8_1_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_11.r suffix5002 = some suffix5007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_11.r ([0, 3371754332050419902, 5, 3672695208014771282, 3600557727874545250] ++ tail) = some tail from by
      intro tail
      rfl) suffix5007
  | decide +kernel

theorem ok_root_8_1_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_11.l suffix5007 = some suffix5008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_11.l ([1839812123865249610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5008
  | decide +kernel

theorem ok_root_8_1_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_11.r suffix5008 = some suffix5008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5008
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
