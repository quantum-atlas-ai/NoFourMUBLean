import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_09.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_7_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_7.l suffix10826 = some suffix10828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_7.l ([0, 997795991023263190] ++ tail) = some tail from by
      intro tail
      rfl) suffix10828
  | decide +kernel

theorem ok_root_4_7_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_7.r suffix10828 = some suffix10828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10828
  | decide +kernel

theorem ok_root_4_7_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_7.l suffix10828 = some suffix10829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_7.l ([205848654790008398] ++ tail) = some tail from by
      intro tail
      rfl) suffix10829
  | decide +kernel

theorem ok_root_4_7_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_7.r suffix10829 = some suffix10829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10829
  | decide +kernel

theorem ok_root_4_7_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_7.l suffix10829 = some suffix10830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_7.l ([1487060734097072126] ++ tail) = some tail from by
      intro tail
      rfl) suffix10830
  | decide +kernel

theorem ok_root_4_7_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_7.r suffix10830 = some suffix10830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10830
  | decide +kernel

theorem ok_root_4_7_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_7.l suffix10830 = some suffix10831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_7.l ([1218490187655421566] ++ tail) = some tail from by
      intro tail
      rfl) suffix10831
  | decide +kernel

theorem ok_root_4_7_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_7.r suffix10831 = some suffix10831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10831
  | decide +kernel

theorem ok_root_4_7_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_7.l suffix10831 = some suffix10832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10832
  | decide +kernel

theorem ok_root_4_7_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_7.r suffix10832 = some suffix10832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10832
  | decide +kernel

theorem ok_root_4_7_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_7.l suffix10832 = some suffix10832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10832
  | decide +kernel

theorem ok_root_4_7_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_7.r suffix10832 = some suffix10832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10832
  | decide +kernel

theorem ok_root_4_7_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_7.l suffix10832 = some suffix10833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_7.l ([1369233575304941566] ++ tail) = some tail from by
      intro tail
      rfl) suffix10833
  | decide +kernel

theorem ok_root_4_7_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_7.r suffix10833 = some suffix10833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10833
  | decide +kernel

theorem ok_root_4_7_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_7.l suffix10833 = some suffix10833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10833
  | decide +kernel

theorem ok_root_4_7_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_7.r suffix10833 = some suffix10833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10833
  | decide +kernel

theorem ok_root_4_7_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_7.l suffix10833 = some suffix10925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_7.l ([0, 1895562452759705546, 837508027031730274, 2065612920440184478, 971574047357804094, 1598334120282432994, 603224561831892674, 1560857944735203326, 0, 515, 448402315192310966, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 169390132950998262, 412749410217500670, 13, 1760516036430694234, 2749808219271531290, 1885724021687004598, 1912402571655974390, 2489421876399539666, 1427478646210520386, 0, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 2596307599924481010, 0, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 3, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 3, 515, 3, 515, 515, 515, 3, 515, 1524961062524931774] ++ tail) = some tail from by
      intro tail
      rfl) suffix10925
  | decide +kernel

theorem ok_root_4_7_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_7.r suffix10925 = some suffix10926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_7.r ([1659752391804636910] ++ tail) = some tail from by
      intro tail
      rfl) suffix10926
  | decide +kernel

theorem ok_root_4_7_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_7.l suffix10926 = some suffix10963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_7.l ([0, 485168751705070902, 88799611761728750, 477378334893258890, 296469337898827774, 548270321007525886, 225177236880889538, 0, 515, 515, 43517895749147966, 16487922672868430, 3, 8478226288670570, 8179601188771866, 515, 515, 7428006972840966, 7427878157458462, 515, 171134488020342402, 8451872277059514, 515, 515, 515, 7462693078539622, 3, 515, 3, 8355072228833226, 3, 515, 3, 7392435986816238, 7750881680990198, 7734800866041110, 7602507317214630] ++ tail) = some tail from by
      intro tail
      rfl) suffix10963
  | decide +kernel

theorem ok_root_4_7_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_7.r suffix10963 = some suffix10964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_7.r ([367660177124945918] ++ tail) = some tail from by
      intro tail
      rfl) suffix10964
  | decide +kernel

theorem ok_root_4_7_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_7.l suffix10964 = some suffix11043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_7.l ([0, 2370557130514370558, 1632372313947783166, 2139760609322860542, 1510101760118362110, 1505822958022643710, 2495590207711948798, 2000616976637317118, 3028063825147686878, 13, 2244755240296968190, 2181678156771733502, 2964447146971271166, 1, 0, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 2802373971082227710, 0, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 2055173172035997694, 2900913400746315774, 2405869921136267262, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11043
  | decide +kernel

theorem ok_root_4_7_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_7.r suffix11043 = some suffix11044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_7.r ([2028291603702870014] ++ tail) = some tail from by
      intro tail
      rfl) suffix11044
  | decide +kernel

theorem ok_root_4_7_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_7.l suffix11044 = some suffix11087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_7.l ([0, 1, 736209902833573886, 1, 1452413003462897662, 1, 1, 0, 515, 515, 1, 515, 1, 515, 515, 312758279170424750, 1, 515, 515, 1, 1, 515, 515, 515, 1, 515, 515, 515, 1, 515, 515, 515, 515, 515, 515, 515, 515, 1262936389575847934, 601269000706162686, 1, 1874810795722321918, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11087
  | decide +kernel

theorem ok_root_4_7_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_7.r suffix11087 = some suffix11088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_7.r ([1078639961874731006] ++ tail) = some tail from by
      intro tail
      rfl) suffix11088
  | decide +kernel

theorem ok_root_4_7_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_7.l suffix11088 = some suffix11262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_7.l ([0, 1291887636777509922, 305864287800079690, 0, 1007, 515, 515, 515, 515, 1007, 1007, 1007, 0, 277142624568089822, 169320193636441074, 515, 3, 515, 42761449004605334, 515, 7164012680740094, 3, 3, 1007, 6469001031196454, 3, 7023352443272366, 112667063870484038, 0, 3, 3, 1007, 3, 1007, 3, 0, 515, 3, 3, 3, 515, 3, 3039036952699257062, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 515, 515, 515, 515, 515, 515, 515, 1007, 3, 515, 515, 1459945854485220050, 515, 3, 515, 515, 515, 515, 515, 515, 3, 1406372764602652982, 515, 3, 515, 2487790200351804502, 0, 3, 515, 3, 3, 3, 515, 3, 515, 3, 3, 3, 3, 3, 515, 3, 3, 3, 3, 3, 3, 3, 515, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 853502617506992126, 2003385107216039998, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 1007, 1007, 1007, 3335337743549150214, 3, 1007, 3, 1486641777765083554, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 78039812676341758] ++ tail) = some tail from by
      intro tail
      rfl) suffix11262
  | decide +kernel

theorem ok_root_4_7_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_7.r suffix11262 = some suffix11263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_7.r ([825733660726177790] ++ tail) = some tail from by
      intro tail
      rfl) suffix11263
  | decide +kernel

theorem ok_root_4_7_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_7.l suffix11263 = some suffix11334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_7.l ([0, 21, 7444817877875690, 7128347373935314, 8864172503668034, 21, 0, 3, 3, 3, 3, 3, 3, 7357552337894370, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7320491409935894, 7497529625983994, 21, 8503936165471306, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6925139503033494, 7260211132926722, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix11334
  | decide +kernel

theorem ok_root_4_7_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_7.r suffix11334 = some suffix11335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_7.r ([6906756875742774] ++ tail) = some tail from by
      intro tail
      rfl) suffix11335
  | decide +kernel

theorem ok_root_4_7_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_7.l suffix11335 = some suffix11495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_7.l ([0, 0, 1007, 515, 515, 2153378552229965822, 1007, 515, 1007, 1007, 1007, 0, 1005538264926978046, 591647204708704078, 515, 1532251901185462270, 515, 888620407488954366, 515, 1982242333149196286, 515, 1, 1007, 1523051303789752318, 852415989139857406, 879437389402775550, 1007, 1586058087164571646, 1370218376375726078, 2459016404995796990, 1973111885697527806, 0, 1007, 761115591139019962, 1954578788173959166, 0, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 1007, 515, 1007, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 2702692779341680638, 0, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 3, 515, 515, 515, 515, 515, 515, 515, 3, 515, 515, 515, 515, 515, 3, 515, 3, 3, 515, 515, 3, 515, 1167000553190752254, 2855350068279185406, 2765348178448060414, 2369375283265638398, 2288362957553561598, 0, 1007, 1007, 1007, 1007, 1007, 1007, 515, 1007, 1007, 515, 1007, 1007, 1007, 2594079219595100038, 0, 3, 1007, 3, 3, 1007, 1007, 1973068235504644094, 1964060920365518846, 1007, 1007, 3, 3, 1007, 1007, 1990933048939401214, 3, 3, 3, 3, 515, 515, 3, 3, 3, 3, 3, 3, 1007, 1007, 3, 3, 0, 1121533651678158062, 3, 2792326370815520766, 2369243547915530238, 3, 2387108498709491710, 17, 2350886222071042022, 2260857901006991358] ++ tail) = some tail from by
      intro tail
      rfl) suffix11495
  | decide +kernel

theorem ok_root_4_7_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_7.r suffix11495 = some suffix11496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_7.r ([1684879783825666046] ++ tail) = some tail from by
      intro tail
      rfl) suffix11496
  | decide +kernel

theorem ok_root_4_7_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_7.l suffix11496 = some suffix11581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_7.l ([0, 546645671378804734, 1442188915083767806, 329963119479611390, 1414710152301916158, 0, 3, 515, 366704717659004758, 222589529650200518, 515, 515, 1095689378833817598, 1, 3, 3, 3, 3, 515, 1496126711821357054, 1104573484292386814, 1068562202242347006, 3, 3, 3, 3, 515, 515, 515, 515, 3, 3, 3, 3, 3, 3, 3, 3, 708500553022799870, 411801513406406654, 357775519448649726, 1838382068428197886, 1739346556703567870, 1316373955255611390, 1, 0, 3, 3, 3, 3, 3, 1523007623603367934, 3, 1086449100319215614, 3, 3, 3, 3, 3, 1540881344720572414, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5033512413384590, 195233284955000830, 150249618823032830, 1810920940786192382, 1711894216577208318, 1279980343614132222, 1149428464967421950] ++ tail) = some tail from by
      intro tail
      rfl) suffix11581
  | decide +kernel

theorem ok_root_4_7_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_7.r suffix11581 = some suffix11582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_7.r ([523321071363411966] ++ tail) = some tail from by
      intro tail
      rfl) suffix11582
  | decide +kernel

theorem ok_root_4_7_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_4.v).add T4_7.v).add T5_7.v) T1_8 T2_9 T3_4 T4_7 T5_7 suffix10825 = some suffix11582 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_9 T3_4 T4_7 T5_7 suffix10826 = some suffix11582
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10831)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
            · exact ok_root_4_7_7_b0
            · exact ok_root_4_7_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
            · exact ok_root_4_7_7_b2
            · exact ok_root_4_7_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
            · exact ok_root_4_7_7_b4
            · exact ok_root_4_7_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10831)
            · exact ok_root_4_7_7_b6
            · exact ok_root_4_7_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
            · exact ok_root_4_7_7_b8
            · exact ok_root_4_7_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
            · exact ok_root_4_7_7_b10
            · exact ok_root_4_7_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
            · exact ok_root_4_7_7_b12
            · exact ok_root_4_7_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
            · exact ok_root_4_7_7_b14
            · exact ok_root_4_7_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11088)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10925)
            · exact ok_root_4_7_7_b16
            · exact ok_root_4_7_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
            · exact ok_root_4_7_7_b18
            · exact ok_root_4_7_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11043)
            · exact ok_root_4_7_7_b20
            · exact ok_root_4_7_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
            · exact ok_root_4_7_7_b22
            · exact ok_root_4_7_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11262)
            · exact ok_root_4_7_7_b24
            · exact ok_root_4_7_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11334)
            · exact ok_root_4_7_7_b26
            · exact ok_root_4_7_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11495)
            · exact ok_root_4_7_7_b28
            · exact ok_root_4_7_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11581)
            · exact ok_root_4_7_7_b30
            · exact ok_root_4_7_7_b31

theorem ok_root_4_7_8 : run_root_4_7 T5_8 suffix11582 = some suffix11583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11583
  | decide +kernel

theorem ok_root_4_7_9 : run_root_4_7 T5_9 suffix11583 = some suffix11583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11583
  | decide +kernel

theorem ok_root_4_7_10 : run_root_4_7 T5_10 suffix11583 = some suffix11583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11583
  | decide +kernel

theorem ok_root_4_7_11 : run_root_4_7 T5_11 suffix11583 = some suffix11583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11583
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix4889 = some suffix11583 := by
  have h12 : allH [] run_root_4_7 suffix11583 = some suffix11583 := rfl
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

theorem ok_root_4_8 : run_root_4 T4_8 suffix11583 = some suffix11595 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0, 1098288694256735674, 7831957044927058, 340201908323557374, 0, 412662598866739198, 178369393000026110, 7329922563075042, 6793746890256230, 6775596719501038, 7179452922048278, 1686581854171906046] ++ tail) = some tail from by
      intro tail
      rfl) suffix11595
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix11595 = some suffix11598 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([97735840712712190, 2056000941777231518, 3099929834340491078] ++ tail) = some tail from by
      intro tail
      rfl) suffix11598
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix11598 = some suffix11601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([5, 3127171849549520270, 4129807380710252222] ++ tail) = some tail from by
      intro tail
      rfl) suffix11601
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix11601 = some suffix11601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11601
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2633 = some suffix11601 := by
  have h12 : allH [] run_root_4 suffix11601 = some suffix11601 := rfl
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

theorem ok_root_5 : run_root T3_5 suffix11601 = some suffix11632 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4562154280775115038, 17, 17, 0, 3449763466303565670, 2900325085093702742, 0, 0, 0, 3108247088469020670, 2532670953281478654, 3197563969369926830, 2765217662708846014, 2955073697361759614, 2324191114222686206, 0, 2648958336101011454, 1965216713772478462, 2413936299567804014, 1729908675182653438, 1414770458341126142, 1513619801705476094, 0, 0, 340630492309577726, 1492048345174290430, 3464383141139979710, 0, 3689290735288327766, 3616397469498420430, 3671417477541142046] ++ tail) = some tail from by
      intro tail
      rfl) suffix11632
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix11632 = some suffix11634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([17, 3697462777827232010] ++ tail) = some tail from by
      intro tail
      rfl) suffix11634
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix11634 = some suffix11641 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 0, 3869074679622896846, 3554385647070145822, 3716616096667651198] ++ tail) = some tail from by
      intro tail
      rfl) suffix11641
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix11641 = some suffix11648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 9, 3190688864417082090, 3262491199958936378, 9, 3172287283196152730, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11648
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix11648 = some suffix11674 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2936354173118675778, 0, 1983117268224547634, 2594397389603207514, 0, 1005906809887161614, 1972584222480481130, 2540036995542862226, 0, 17, 0, 0, 3369368295049789446, 17, 0, 0, 4275317558028996614, 0, 4237894752441922578, 3434242401378507194, 0, 0, 4023185883522930450, 9, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11674
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix11674 = some suffix11706 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 5, 0, 7074799339379918, 951862988132842114, 0, 0, 2099071353914128322, 1288036522389068378, 0, 2954368144224236922, 2720180912253900618, 2567058516316399794, 4318956603070181046, 0, 3432427399708205062, 3224584268414649634, 0, 3352885949386804010, 0, 3780334053209645062, 0, 3886762424386011998, 3472281381062018458, 3699592752075193518, 4330492524901767458, 0, 0, 4203098881838434258, 0, 313125741773979558, 7145039959489750] ++ tail) = some tail from by
      intro tail
      rfl) suffix11706
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix11706 = some suffix11722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7196293281020730, 7065060554873522, 5, 6457451943172970, 6845210104384098, 2026625719580063858, 3317261772353219346, 3681877420452088586, 13, 4501787639787207146, 4042385293474478178, 3408091624973015138, 2400011337674529362, 17, 1292529620349234050, 1301536304350784450] ++ tail) = some tail from by
      intro tail
      rfl) suffix11722
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_9.v) T1_8 T2_9 L3 L4 L5 suffix0 = some suffix11722 := by
  have h12 : allH [] run_root suffix11722 = some suffix11722 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_09
