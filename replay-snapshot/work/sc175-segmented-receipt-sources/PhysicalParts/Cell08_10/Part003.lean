import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_10.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_7_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.l T4_7.l T5_6.r suffix2649 = some suffix2652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.l T4_7.l T5_6.r ([0, 1172453227972994354, 619170180757464738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2652
  | decide +kernel

theorem ok_root_4_7_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.l T4_7.r T5_6.l suffix2652 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.l T4_7.r T5_6.l ([1106077910282871246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_4_7_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.l T4_7.r T5_6.r suffix2653 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.l T4_7.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_4_7_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.r T4_7.l T5_6.l suffix2653 = some suffix2657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.r T4_7.l T5_6.l ([0, 2450582717404432394, 2207071678177692106, 1748381815448865314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2657
  | decide +kernel

theorem ok_root_4_7_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.r T4_7.l T5_6.r suffix2657 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.r T4_7.l T5_6.r ([1324119862206375978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_4_7_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.r T4_7.r T5_6.l suffix2658 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.r T4_7.r T5_6.l ([2018668161944373346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_4_7_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.r T4_7.r T5_6.r suffix2659 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.r T4_7.r T5_6.r ([770748852957973574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.l T4_7.l T5_6.l suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.l T4_7.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.l T4_7.l T5_6.r suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.l T4_7.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.l T4_7.r T5_6.l suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.l T4_7.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.l T4_7.r T5_6.r suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.l T4_7.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.r T4_7.l T5_6.l suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.r T4_7.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.r T4_7.l T5_6.r suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.r T4_7.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.r T4_7.r T5_6.l suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.r T4_7.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.r T4_7.r T5_6.r suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.r T4_7.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4_7_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.l T4_7.l T5_6.l suffix2660 = some suffix2787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.l T4_7.l T5_6.l ([0, 1, 2155784388478967814, 2056855013725724678, 1696690249148260358, 2632216979722682374, 2395994152885694470, 2101135932854263822, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 2271709236132331526, 2110046074371375110, 1623508081799159974, 1, 2516054319646851078, 1, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 2992680094191181830, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 2623605372532809734, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 1, 2749283533064871942, 1, 2272104845351911430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2787
  | decide +kernel

theorem ok_root_4_7_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.l T4_7.l T5_6.r suffix2787 = some suffix2992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.l T4_7.l T5_6.r ([0, 1840629111670685702, 1142936680003092486, 233526318213914630, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 761424995794158574, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 0, 919, 919, 919, 919, 919, 919, 1042367808125428382, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 1068344493217796802, 0, 919, 919, 919, 919, 919, 919, 919, 3, 919, 919, 919, 919, 919, 919, 919, 3, 919, 3, 919, 3, 919, 919, 919, 919, 919, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 0, 919, 919, 919, 919, 919, 3371657189855137798, 919, 1247894673234588734, 919, 919, 919, 919, 0, 919, 919, 919, 3, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 3, 919, 3, 919, 919, 919, 3, 919, 919, 919, 919, 919, 919, 919, 919, 0, 3, 3, 3, 3, 919, 3, 3, 3, 919, 919, 919, 919, 919, 3, 3, 3, 3, 3, 3, 3, 3, 919, 3, 3, 919, 919, 3, 3, 1840646737994342406, 2604825280282312710, 1767455662954569734, 627508877062123606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2992
  | decide +kernel

theorem ok_root_4_7_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.l T4_7.r T5_6.l suffix2992 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.l T4_7.r T5_6.l ([0, 1615788471330570246, 1008022630396239878, 13, 1069987540004545674, 1105893191713260334, 2065985298060984326, 1696826528351535110, 945121829164613638, 2065458901936472070, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 13, 1025145057391568138, 1714660658363891718, 2074289921616371718, 1551775942875971750, 1061033116922602438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_4_7_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.l T4_7.r T5_6.r suffix3039 = some suffix3139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.l T4_7.r T5_6.r ([0, 8593258734153742, 439422019664135786, 6988236900706402, 511338876180620546, 0, 919, 919, 919, 3, 919, 919, 919, 919, 919, 3, 919, 1211, 919, 3, 919, 3, 919, 919, 919, 919, 919, 107680555098251270, 8637213127565502, 21, 0, 919, 3, 919, 3, 919, 3, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 3, 919, 3, 919, 3, 919, 3, 919, 919, 919, 919, 919, 919, 919, 919, 0, 3, 3, 3, 3, 3, 3, 3, 3, 919, 919, 919, 3, 919, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 367557939261777666, 7172859987560674, 1174391534110261254, 681450917034087174, 60794195465536778, 448473198973502882, 7041013081868186] ++ tail) = some tail from by
      intro tail
      rfl) suffix3139
  | decide +kernel

theorem ok_root_4_7_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.r T4_7.l T5_6.l suffix3139 = some suffix3210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.r T4_7.l T5_6.l ([0, 2945697201044743882, 2720182787719334146, 2432928958398547906, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 17, 2485995494910766350, 17, 13, 2135409908108027906, 3724485512689272034, 4062254820032844482, 2964116219392960130, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 339, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 3017419439108459498, 2972384254163839962, 2801247142048918742, 3215578480224826858, 2847119386360620242, 2648512401857169162, 2756211223260892074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3210
  | decide +kernel

theorem ok_root_4_7_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.r T4_7.l T5_6.r suffix3210 = some suffix3351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.r T4_7.l T5_6.r ([0, 0, 919, 919, 919, 919, 919, 919, 919, 17, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 1071864995557484714, 2305851260900838830, 17, 17, 1792819677129476570, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 339, 919, 919, 919, 919, 919, 0, 919, 919, 919, 17, 919, 919, 919, 919, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 339, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 0, 919, 919, 919, 3, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 3, 3, 3, 919, 919, 919, 3, 919, 919, 919, 3, 919, 919, 919, 919, 17, 2630110072950754694, 2467980224607333902, 17, 17, 2341880444496914786, 2035635163289652026, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3351
  | decide +kernel

theorem ok_root_4_7_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.r T4_7.r T5_6.l suffix3351 = some suffix3388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.r T4_7.r T5_6.l ([0, 13, 1667629283131402802, 13, 2379215615955871714, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 13, 1604825178525149858, 2630445226000452710, 2449993377532513838, 13, 13, 2072676172245911642, 2440959781601914062] ++ tail) = some tail from by
      intro tail
      rfl) suffix3388
  | decide +kernel

theorem ok_root_4_7_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.r T4_7.r T5_6.r suffix3388 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.r T4_7.r T5_6.r ([0, 1253139787839597506, 762084700903091566, 1837618178157154022, 1549246970208194542, 1289085022025542242, 0, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 3, 919, 3, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 0, 3, 3, 3, 3, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 919, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 919, 3, 919, 3, 1163340473739799606, 618290569786461670, 2215779533987213054, 1990599278034415502, 1747880436674957126, 1441600306103054334, 1469149842728514946, 590310199280920286, 1217278116227812074, 708248213192043630, 2233793915509943702, 2026628083802869294, 13, 1441319002908528494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_4_7_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.l T4_7.l T5_6.l suffix3473 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.l T4_7.l T5_6.l ([2497038390154141702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel

theorem ok_root_4_7_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.l T4_7.l T5_6.r suffix3474 = some suffix3475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.l T4_7.l T5_6.r ([1721979793511923718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3475
  | decide +kernel

theorem ok_root_4_7_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.l T4_7.r T5_6.l suffix3475 = some suffix3476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.l T4_7.r T5_6.l ([1920859567833997318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3476
  | decide +kernel

theorem ok_root_4_7_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.l T4_7.r T5_6.r suffix3476 = some suffix3477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.l T4_7.r T5_6.r ([195805427130065438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3477
  | decide +kernel

theorem ok_root_4_7_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.r T4_7.l T5_6.l suffix3477 = some suffix3478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.r T4_7.l T5_6.l ([2810633192932639686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3478
  | decide +kernel

theorem ok_root_4_7_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.r T4_7.l T5_6.r suffix3478 = some suffix3479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.r T4_7.l T5_6.r ([2287836914724538210] ++ tail) = some tail from by
      intro tail
      rfl) suffix3479
  | decide +kernel

theorem ok_root_4_7_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.r T4_7.r T5_6.l suffix3479 = some suffix3480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.r T4_7.r T5_6.l ([2351784999934190970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3480
  | decide +kernel

theorem ok_root_4_7_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.r T4_7.r T5_6.r suffix3480 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.r T4_7.r T5_6.r ([1081827080832275994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_4_7_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_4.v).add T4_7.v).add T5_6.v) T1_8 T2_10 T3_4 T4_7 T5_6 suffix2641 = some suffix3481 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_4 T4_7 T5_6 suffix2642 = some suffix3481
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
            · exact ok_root_4_7_6_b0
            · exact ok_root_4_7_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
            · exact ok_root_4_7_6_b2
            · exact ok_root_4_7_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
            · exact ok_root_4_7_6_b4
            · exact ok_root_4_7_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
            · exact ok_root_4_7_6_b6
            · exact ok_root_4_7_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b8
            · exact ok_root_4_7_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b10
            · exact ok_root_4_7_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b12
            · exact ok_root_4_7_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b14
            · exact ok_root_4_7_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2787)
            · exact ok_root_4_7_6_b16
            · exact ok_root_4_7_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
            · exact ok_root_4_7_6_b18
            · exact ok_root_4_7_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_4_7_6_b20
            · exact ok_root_4_7_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3388)
            · exact ok_root_4_7_6_b22
            · exact ok_root_4_7_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3474)
            · exact ok_root_4_7_6_b24
            · exact ok_root_4_7_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
            · exact ok_root_4_7_6_b26
            · exact ok_root_4_7_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3478)
            · exact ok_root_4_7_6_b28
            · exact ok_root_4_7_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_4_7_6_b30
            · exact ok_root_4_7_6_b31

theorem ok_root_4_7_7 : run_root_4_7 T5_7 suffix3481 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_7 ([0, 0, 530806688742367238, 1216193554061854246, 0, 734326638953654218, 3, 3, 3, 3, 3, 3, 3, 0, 21, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 0, 1139418941066604286, 17, 0, 1007, 3, 919, 3, 3, 3, 1007, 3, 3, 3, 919, 1738396450052362070, 17, 1810454748355947686, 0, 0, 3, 3, 919, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 743647041881829374, 5686637113167790, 21, 1792440619837468670, 1684441867877699582, 1234548754994851838, 589980318675971790, 104629523892301334, 17, 203232082211409918, 391821566049180846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_4_7_8 : run_root_4_7 T5_8 suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_4_7_9 : run_root_4_7 T5_9 suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_4_7_10 : run_root_4_7 T5_10 suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_4_7_11 : run_root_4_7 T5_11 suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2631 = some suffix3555 := by
  have h12 : allH [] run_root_4_7 suffix3555 = some suffix3555 := rfl
  have h11 := prepend (f := run_root_4_7) ok_root_4_7_11 h12
  have h10 := prepend (f := run_root_4_7) ok_root_4_7_10 h11
  have h9 := prepend (f := run_root_4_7) ok_root_4_7_9 h10
  have h8 := prepend (f := run_root_4_7) ok_root_4_7_8 h9
  have h7 := prepend (f := run_root_4_7) ok_root_4_7_7 h8
  have h6 := prepend (f := run_root_4_7) ok_root_4_7_6 h7
  have h5 := prepend (f := run_root_4_7) ok_root_4_7_5 h6
  have h4 := prepend (f := run_root_4_7) ok_root_4_7_4 h5
  have h3 := prepend (f := run_root_4_7) ok_root_4_7_3 h4
  have h2 := prepend (f := run_root_4_7) ok_root_4_7_2 h3
  have h1 := prepend (f := run_root_4_7) ok_root_4_7_1 h2
  have h0 := prepend (f := run_root_4_7) ok_root_4_7_0 h1
  exact h0

theorem ok_root_4_8 : run_root_4 T4_8 suffix3555 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0, 0, 836495250235572990, 7365892796999762, 1776261031138216274, 330341668272221502, 0, 6248625221086654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix3563 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix3563 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix3563 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2599 = some suffix3563 := by
  have h12 : allH [] run_root_4 suffix3563 = some suffix3563 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix3563 = some suffix3581 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3940657514925769710, 3341678494028408442, 0, 0, 0, 0, 2900326308618193506, 2603088222458866578, 2810254942322273178, 2269822420672654606, 17, 17, 2756211609791408490, 2305851183621524242, 0, 1783433163258383878, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3581
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3581 = some suffix3586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([17, 3458772243546842794, 0, 0, 3125505488718334402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3586
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3586 = some suffix3608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3770031117793499066, 0, 0, 2946790568690194922, 3055288044706864574, 0, 2993198427602426754, 0, 0, 3915125869978328958, 3724484426316373902, 2866437819809668374, 3464312475762073598, 2884004673264557574, 0, 3735580602632511086, 3968708338816474982, 3002074251835481074, 3127682910723775806, 3388416768937565518, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3608
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3608 = some suffix3635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 3334461595316132306, 0, 0, 0, 3146619691050172270, 2750567245447962230, 2543138388987486206, 0, 2993383495676296686, 2965913468967152902, 9, 2804584404599447062, 2867599786649853438, 2741244038950035046, 2858240855058726342, 2534557336354971062, 2480210795876773086, 9, 0, 0, 0, 2740707537405881750, 2920860206924672246, 2902133281931177462, 2947266181257161822, 3037074024726138158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3635
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3635 = some suffix3790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 0, 3170541536973275934, 5, 0, 3254089030802923518, 0, 3388381212801163270, 3789430363937644550, 3510541429608415238, 0, 3886807911923122182, 4607551270336008198, 3661434218695579146, 4338377766203298318, 3527606039599661062, 3987158190097682438, 4409032564636160486, 4111794215926964830, 4076733237741051910, 3769520798563550314, 0, 0, 4609595523417149646, 4177417393624928262, 4511272700026557326, 0, 0, 4149463921310307354, 3824522939571640042, 3942702520341632522, 3680913200125056994, 4311373734368777226, 3932301579067070234, 3770782959817201698, 3896324996397537146, 3726827951044433810, 3537166825378814106, 3852542721642206602, 3681106765719541498, 5, 0, 4095684736993727602, 3879115959163688506, 21, 3762250895312557826, 4420067261759361446, 4014065747385914626, 4168111526302979114, 3852278890349205098, 4059506380707468522, 3924547753526433274, 4402466330834702342, 4257664996382610134, 4465657334022017510, 4059726188468245690, 3924028904582420050, 4582065044262490502, 4121941135255934242, 21, 3942210231232108178, 4113461701121152258, 3978529470792341002, 4510508835722858502, 4374617960765985510, 4609772650686861782, 4167724721539912914, 0, 3752689594106124154, 5, 3788362244140570418, 3671677439966189554, 3572215575386003714, 3888052755356456546, 5, 5, 3959916990184822130, 3797387018393098034, 3825090252784014994, 3689621512714721234, 3869136869476276082, 17, 3734521203872766002, 3616961369368172898, 3932965683612096130, 3825090286959204130, 3734754300178470890, 4049782369010324906, 3869172019488626562, 3896989594406622914, 3743458077383333906, 0, 4006192693603472874, 3744473716386436970, 5, 4249589726924772394, 3924802651153241626, 5, 3825450617367697306, 21, 4023837948221855290, 3915953626643699522, 0, 5, 5, 3726239570262497122, 5, 5, 3644831626396965050, 5, 3789184480573396890, 3662696594488170634, 3717364191917512762, 5, 4607796825846650178, 3769520296026634394, 0, 4256780972072113466, 4050120794842339010, 4509558943978099446, 4284721666338067690, 0, 3976853936354105282, 3815330996367136898, 4148606577177269730, 3949893859693041626, 3986885759524148986, 3815260662041417834, 4265366036238308906, 4076733546138441538, 3895991298322077914, 0, 4131880453109978722, 0, 3707697363314284818, 3870126197182568410, 3716550742710950114, 3789351477206587530, 3644805246582004034, 3788362114846955858, 0, 3724995044327823298, 3460271809658624154, 3517319056007616690, 3698149101720836546, 0, 3628214943037266002, 5, 0, 0, 9, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3790
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_10.v).add v.v) T1_8 T2_10 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix3790 = some suffix3790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3790
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix3790 = some suffix3792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([2476987003530844602, 2161734823909317250] ++ tail) = some tail from by
      intro tail
      rfl) suffix3792
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix3792 = some suffix3797 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 2974902672311145986, 3018558172605444894, 2756210241295660402, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3797
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix3797 = some suffix3814 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0, 2957044170446507334, 2885048149235772710, 2579278448859222014, 2633286374568984430, 2389889684661038750, 2497940891471547998, 2759395959651052410, 3019745362437230598, 3099965955060424710, 3206570359506502310, 2119244996828732542, 0, 3073918065109803006, 3029189726042349558, 2344731810283397054, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3814
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix3814 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([0, 0, 1, 3388882151916158982, 1, 3208843814083272710, 0, 3432489290446389254, 3797482947307315206, 3215577378962802098, 3117997062087131142, 3172111665082884102, 0, 1, 3995475506316898310, 1, 2829670993929314310, 3627257419388862470, 1, 3742737159486373894, 3582396975424290822, 4211146997120135174, 1, 2982375481059672070, 1, 1, 3762163158166511622, 2929401044316446726, 0, 3463276299131999610, 3986169454722961718, 2757029022740086790, 3341678842704041546, 2540037469452142066, 4093842429424710086, 3332671703553521354, 2945538109705576454, 2431951241519908562, 1947315932409331718, 2495661163210874886, 3526325925160026134, 3976685501618118710, 3017418651442841330, 3432338194076782598, 2648122829399009042, 3234739813158961158, 17, 0, 3672284232821710854, 4147823700023001382, 3161973988287717382, 1, 3915021705631023110, 1, 3055281871419482118, 4058798278527328262, 3181083516564217862, 0, 17, 2576066042898097866, 3904629311429022542, 17, 2990397844539802110, 2485994222073661338, 17, 17, 2954368695023313894, 17, 3046221371880939526, 2792238679252341278, 0, 2801246556674246354, 17, 2687066667061616286] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

noncomputable def run_root_10_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_10.v).add T4_5.v).add v.v) T1_8 T2_10 T3_10 T4_5 v

theorem ok_root_10_5_0 : run_root_10_5 T5_0 suffix3888 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_10_5_1 : run_root_10_5 T5_1 suffix3888 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_10_5_2 : run_root_10_5 T5_2 suffix3888 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_10_5_3 : run_root_10_5 T5_3 suffix3888 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_10_5_4 : run_root_10_5 T5_4 suffix3888 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_10_5_5 : run_root_10_5 T5_5 suffix3888 = some suffix3896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_5 ([0, 4087554850183241734, 4187507633710777730, 0, 1, 3935132970625785862, 4611234164380901518, 3646141123071819782] ++ tail) = some tail from by
      intro tail
      rfl) suffix3896
  | decide +kernel

theorem ok_root_10_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.l T4_5.l T5_6.l suffix3897 = some suffix3913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.l T4_5.l T5_6.l ([0, 4392825101113274374, 4003945620170610050, 4420496917813793678, 3788761706365196234, 3083023563891236870, 2747941091253544170, 3656153247093170350, 3018820009982289890, 4608663554336903174, 3931650325328868922, 4609480778668299222, 4022504632839313522, 3235916874863329286, 2819576146409309642, 3036424720151988554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3913
  | decide +kernel

theorem ok_root_10_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.l T4_5.l T5_6.r suffix3913 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.l T4_5.l T5_6.r ([0, 3224584990466021706, 3459097480392612458, 3116498401681635714, 3440757506199247626, 2350885563422140946, 2431949669754637438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_10_5_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.l T4_5.r T5_6.l suffix3920 = some suffix3921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.l T4_5.r T5_6.l ([4610102755401406442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3921
  | decide +kernel

theorem ok_root_10_5_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.l T4_5.r T5_6.r suffix3921 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.l T4_5.r T5_6.r ([3933130152107580090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_10_5_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.r T4_5.l T5_6.l suffix3922 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.r T4_5.l T5_6.l ([2992721125268194474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_10_5_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.r T4_5.l T5_6.r suffix3923 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.r T4_5.l T5_6.r ([2315532111834786258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_10_5_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.r T4_5.r T5_6.l suffix3924 = some suffix3925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.r T4_5.r T5_6.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3925
  | decide +kernel

theorem ok_root_10_5_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.r T4_5.r T5_6.r suffix3925 = some suffix3925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.r T4_5.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3925
  | decide +kernel

theorem ok_root_10_5_6_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.l suffix3926 = some suffix3927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.l ([3880030435045019654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3927
  | decide +kernel

theorem ok_root_10_5_6_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.r suffix3927 = some suffix3928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.r ([4311008894869574054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3928
  | decide +kernel

theorem ok_root_10_5_6_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.l suffix3928 = some suffix3929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.l ([4610097359559479310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3929
  | decide +kernel

theorem ok_root_10_5_6_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.r suffix3929 = some suffix3930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.r ([4316367236836668302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3930
  | decide +kernel

theorem ok_root_10_5_6_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.l suffix3930 = some suffix3931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.l ([3002258498494078982] ++ tail) = some tail from by
      intro tail
      rfl) suffix3931
  | decide +kernel

theorem ok_root_10_5_6_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.r suffix3931 = some suffix3932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.r ([3100088998460948486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3932
  | decide +kernel

theorem ok_root_10_5_6_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.l suffix3932 = some suffix3933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.l ([3318182720581943302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3933
  | decide +kernel

theorem ok_root_10_5_6_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.r suffix3933 = some suffix3934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.r ([3744700935051436158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3934
  | decide +kernel

theorem ok_root_10_5_6_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.l suffix3934 = some suffix3935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.l ([3610131064843247622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3935
  | decide +kernel

theorem ok_root_10_5_6_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.r suffix3935 = some suffix3936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.r ([4059735174010187782] ++ tail) = some tail from by
      intro tail
      rfl) suffix3936
  | decide +kernel

theorem ok_root_10_5_6_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.l suffix3936 = some suffix3937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.l ([4042802152971554822] ++ tail) = some tail from by
      intro tail
      rfl) suffix3937
  | decide +kernel

theorem ok_root_10_5_6_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.r suffix3937 = some suffix3970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.r ([0, 887, 887, 4150114951538676922, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 4258148737810961414, 887, 4186126207835706562, 887, 887, 887, 4528998016710873566, 779, 887, 887, 4429699042724811518, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix3970
  | decide +kernel

theorem ok_root_10_5_6_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.l.l suffix3970 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
