import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_11.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_0.l suffix2995 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_0.l ([2362138011789363994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_4_5_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_0.r suffix2996 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_0.r ([0, 1874640944862146086, 2261163297118302206, 13, 2433922926457277662, 2261866949982056222, 1550478528823815766, 1955076946696245246, 13, 2434371527159196782, 1776810797485181850, 0, 419, 419, 607, 419, 607, 419, 607, 419, 419, 419, 419, 419, 419, 419, 419, 607, 419, 419, 419, 1722917135227800614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_4_5_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_0.l suffix3028 = some suffix3031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_0.l ([0, 1159888017498176218, 457212126662990434] ++ tail) = some tail from by
      intro tail
      rfl) suffix3031
  | decide +kernel

theorem ok_root_4_5_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_0.r suffix3031 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_0.r ([0, 1504734447338843966, 2026624788229058446, 1157429880052256590, 1864495824246287902, 1740386176355990474, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 1226553606639745970, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 1198023831951732734, 1217678348335733998, 1022990024841277302, 0, 607, 607, 607, 379, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 379, 607, 607, 379, 379, 607, 607, 607, 607, 607, 607, 607, 607, 482048265805848470, 0, 379, 379, 379, 379, 379, 379, 379, 379, 607, 607, 1387114324268584702, 607, 607, 607, 607, 379, 379, 379, 379, 379, 379, 379, 379, 607, 379, 743143176019701750, 379, 607, 379, 607, 379, 1308278106715683714, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 419, 607, 379, 419, 419, 607, 607, 607, 607, 607, 607, 607, 419, 607, 607, 618972423278033634, 0, 607, 379, 379, 379, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 379, 379, 379, 379, 607, 379, 379, 379, 607, 379, 607, 379, 607, 607, 607, 379, 1014061990214021110, 572287426751512574, 1254402036568841302, 439241708341738378, 583137148400565278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_4_5_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_0.l suffix3217 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_4_5_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_0.r suffix3217 = some suffix3220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_0.r ([0, 13, 3295209965029837814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3220
  | decide +kernel

theorem ok_root_4_5_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_0.l suffix3220 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_0.l ([2200712112118183906] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_4_5_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_0.r suffix3221 = some suffix3300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_0.r ([0, 2011983139495860314, 3969619610931534398, 1741750007695931002, 0, 607, 607, 607, 607, 607, 607, 607, 1652069003243116402, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 419, 607, 607, 607, 419, 607, 607, 607, 419, 607, 607, 607, 607, 607, 1399753830781941098, 0, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 379, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 2517509176900809702, 1968069885434974742, 2355380105711743462, 1571329664733902978, 1372934602720540346, 1959062831764370390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3300
  | decide +kernel

theorem ok_root_4_5_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_0.l suffix3300 = some suffix3402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_0.l ([0, 13, 2028009622989843910, 1190612771175066766, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 13, 0, 1087, 13, 291, 1087, 1087, 1087, 1087, 1087, 1087, 291, 1087, 1087, 1087, 1087, 1087, 1506902683409373514, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 13, 291, 291, 291, 291, 291, 291, 291, 13, 291, 291, 291, 1087, 291, 291, 291, 291, 291, 291, 1677098287710612758, 1190384072831815110, 13, 1479740348106324626, 1856960798205726190, 1162918350224256670, 1634336142475409094, 0, 291, 291, 291, 291, 291, 291, 1087, 291, 291, 1087, 291, 1451988675186937150, 798667662416498174, 1696062663759211202, 1151144701201603170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3402
  | decide +kernel

theorem ok_root_4_5_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix3403 = some suffix3436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l ([0, 1087, 419, 291, 291, 1087, 419, 291, 291, 1087, 419, 1087, 419, 419, 419, 291, 419, 1087, 1087, 291, 291, 1087, 419, 291, 291, 1087, 419, 1087, 419, 1087, 419, 1087, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3436
  | decide +kernel

theorem ok_root_4_5_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix3436 = some suffix3437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r ([3535454586187816918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3437
  | decide +kernel

theorem ok_root_4_5_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix3437 = some suffix3470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3470
  | decide +kernel

theorem ok_root_4_5_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix3470 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r ([0, 291, 419, 291, 291, 291, 291, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 291, 291, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_4_5_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix3503 = some suffix3536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l ([0, 1087, 419, 291, 291, 1087, 419, 1087, 419, 419, 419, 419, 419, 1087, 419, 1087, 419, 1087, 419, 291, 291, 1087, 1087, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 1087, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3536
  | decide +kernel

theorem ok_root_4_5_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix3536 = some suffix3569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3569
  | decide +kernel

theorem ok_root_4_5_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix3569 = some suffix3602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3602
  | decide +kernel

theorem ok_root_4_5_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix3602 = some suffix3635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r ([0, 291, 291, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3635
  | decide +kernel

theorem ok_root_4_5_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix3635 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l ([2036779327816707806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_4_5_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix3636 = some suffix3637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r ([2720698083243511806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3637
  | decide +kernel

theorem ok_root_4_5_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix3637 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l ([0, 607, 419, 291, 291, 291, 291, 291, 291, 607, 419, 607, 607, 607, 419, 607, 419, 1087, 419, 291, 291, 291, 291, 291, 291, 779611227883753470, 1162118489841094654, 707500986128322558, 1094520626626195454, 1087, 419, 437838732682477382, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_5_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix3670 = some suffix3703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r ([0, 419, 419, 291, 419, 419, 419, 291, 291, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 291, 419, 419, 419, 291, 291, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3703
  | decide +kernel

theorem ok_root_4_5_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix3703 = some suffix3729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1087, 419, 419, 419, 1087, 419, 1087, 419, 419, 1087, 419, 419, 1087, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3729
  | decide +kernel

theorem ok_root_4_5_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix3729 = some suffix3761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3761
  | decide +kernel

theorem ok_root_4_5_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix3761 = some suffix3794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 607, 419, 291, 291, 607, 419, 607, 291, 607, 419, 607, 419, 291, 291, 291, 291, 1087, 291, 291, 291, 1087, 419, 291, 291, 1087, 419, 1087, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3794
  | decide +kernel

theorem ok_root_4_5_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix3794 = some suffix3827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r ([0, 419, 419, 291, 291, 419, 419, 291, 291, 419, 419, 419, 419, 419, 419, 419, 419, 291, 419, 291, 291, 419, 419, 291, 291, 419, 419, 291, 419, 419, 419, 291, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3827
  | decide +kernel

theorem ok_root_4_5_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix3827 = some suffix3828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l ([2612769901903708158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3828
  | decide +kernel

theorem ok_root_4_5_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix3828 = some suffix3829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r ([3306299105545821798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3829
  | decide +kernel

theorem ok_root_4_5_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix3829 = some suffix3857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1087, 291, 291, 291, 291, 1087, 291, 1087, 1087, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3857
  | decide +kernel

theorem ok_root_4_5_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix3857 = some suffix3889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r ([0, 291, 1087, 291, 291, 291, 419, 291, 291, 1087, 419, 291, 291, 291, 419, 291, 291, 1087, 291, 1087, 1087, 1087, 291, 291, 1087, 1087, 291, 1087, 1087, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3889
  | decide +kernel

theorem ok_root_4_5_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix3889 = some suffix3918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l ([0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 419, 1087, 419, 1087, 1087, 1087, 419, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix3918
  | decide +kernel

theorem ok_root_4_5_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix3918 = some suffix3948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r ([0, 419, 419, 419, 1087, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 419, 419, 419, 1087, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix3948
  | decide +kernel

theorem ok_root_4_5_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix3948 = some suffix3981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1087, 291, 291, 291, 1087, 291, 291, 291, 1087, 1087, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix3981
  | decide +kernel

theorem ok_root_4_5_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix3981 = some suffix4014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r ([0, 291, 291, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 291, 419, 291, 291, 291, 1087, 291, 291, 1087, 1087, 291, 291, 419, 419, 291, 291, 419, 419, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4014
  | decide +kernel

theorem ok_root_4_5_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix4014 = some suffix4015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l ([1784639321519558470] ++ tail) = some tail from by
      intro tail
      rfl) suffix4015
  | decide +kernel

theorem ok_root_4_5_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix4015 = some suffix4016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r ([2549702223979151358] ++ tail) = some tail from by
      intro tail
      rfl) suffix4016
  | decide +kernel

theorem ok_root_4_5_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix4016 = some suffix4040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l ([0, 1087, 1087, 291, 291, 1087, 419, 291, 291, 1087, 1087, 1087, 419, 1087, 1087, 1087, 1087, 1087, 1087, 291, 291, 1087, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix4040
  | decide +kernel

theorem ok_root_4_5_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix4040 = some suffix4073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r ([0, 419, 419, 291, 419, 419, 419, 291, 291, 419, 419, 1087, 419, 419, 419, 419, 419, 1087, 1087, 1087, 1087, 419, 419, 291, 419, 1087, 1087, 1087, 1087, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix4073
  | decide +kernel

theorem ok_root_4_5_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix4073 = some suffix4096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l ([0, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 419, 1087, 419, 419, 1087, 419, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix4096
  | decide +kernel

theorem ok_root_4_5_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix4096 = some suffix4129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r ([0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix4129
  | decide +kernel

theorem ok_root_4_5_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix4129 = some suffix4162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l ([0, 1087, 291, 291, 291, 1087, 419, 291, 291, 1087, 419, 1087, 291, 1087, 419, 1087, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 1087, 1087, 1087, 419, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix4162
  | decide +kernel

theorem ok_root_4_5_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix4162 = some suffix4195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r ([0, 419, 419, 291, 291, 419, 419, 291, 291, 419, 419, 291, 419, 419, 419, 291, 419, 419, 419, 291, 291, 419, 419, 291, 291, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix4195
  | decide +kernel

theorem ok_root_4_5_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_0.r suffix3402 = some suffix4195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.l T4_5.l T5_0.r suffix3403 = some suffix4195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
            · exact ok_root_4_5_0_b17_b0
            · exact ok_root_4_5_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3470)
            · exact ok_root_4_5_0_b17_b2
            · exact ok_root_4_5_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_4_5_0_b17_b4
            · exact ok_root_4_5_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_4_5_0_b17_b6
            · exact ok_root_4_5_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_4_5_0_b17_b8
            · exact ok_root_4_5_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_5_0_b17_b10
            · exact ok_root_4_5_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_4_5_0_b17_b12
            · exact ok_root_4_5_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3794)
            · exact ok_root_4_5_0_b17_b14
            · exact ok_root_4_5_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
            · exact ok_root_4_5_0_b17_b16
            · exact ok_root_4_5_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
            · exact ok_root_4_5_0_b17_b18
            · exact ok_root_4_5_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
            · exact ok_root_4_5_0_b17_b20
            · exact ok_root_4_5_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
            · exact ok_root_4_5_0_b17_b22
            · exact ok_root_4_5_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4015)
            · exact ok_root_4_5_0_b17_b24
            · exact ok_root_4_5_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4040)
            · exact ok_root_4_5_0_b17_b26
            · exact ok_root_4_5_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4096)
            · exact ok_root_4_5_0_b17_b28
            · exact ok_root_4_5_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4162)
            · exact ok_root_4_5_0_b17_b30
            · exact ok_root_4_5_0_b17_b31

theorem ok_root_4_5_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_5.r T5_0.l suffix4195 = some suffix4274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_5.r T5_0.l ([0, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 590241150576679942, 799899114845108138, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 374726765457923750, 5256412845727046, 790663217083464138, 295153570334898146, 608774033242852646, 0, 291, 291, 291, 291, 291, 291, 291, 291, 214353566205211502, 5726557120462350, 160449540510300498, 7196242387818274] ++ tail) = some tail from by
      intro tail
      rfl) suffix4274
  | decide +kernel

theorem ok_root_4_5_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix4275 = some suffix4308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4308
  | decide +kernel

theorem ok_root_4_5_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix4308 = some suffix4341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4341
  | decide +kernel

theorem ok_root_4_5_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix4341 = some suffix4370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4370
  | decide +kernel

theorem ok_root_4_5_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix4370 = some suffix4403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4403
  | decide +kernel

theorem ok_root_4_5_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix4403 = some suffix4436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4436
  | decide +kernel

theorem ok_root_4_5_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix4436 = some suffix4469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4469
  | decide +kernel

theorem ok_root_4_5_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix4469 = some suffix4502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4502
  | decide +kernel

theorem ok_root_4_5_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix4502 = some suffix4535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4535
  | decide +kernel

theorem ok_root_4_5_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l suffix4535 = some suffix4568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 607, 607, 607, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 626374740443590654, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4568
  | decide +kernel

theorem ok_root_4_5_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r suffix4568 = some suffix4601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 379, 379, 379, 379, 291, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 607, 379, 291, 379, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4601
  | decide +kernel

theorem ok_root_4_5_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l suffix4601 = some suffix4630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 545107843228577790, 379, 379, 291, 291, 4992263825694558, 291, 291, 291, 291, 291, 291, 291, 291, 291, 379, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4630
  | decide +kernel

theorem ok_root_4_5_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r suffix4630 = some suffix4663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r ([0, 291, 291, 291, 379, 291, 291, 291, 291, 379, 379, 379, 379, 291, 291, 291, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 379, 379, 379, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4663
  | decide +kernel

theorem ok_root_4_5_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l suffix4663 = some suffix4696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4696
  | decide +kernel

theorem ok_root_4_5_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r suffix4696 = some suffix4729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4729
  | decide +kernel

theorem ok_root_4_5_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l suffix4729 = some suffix4762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4762
  | decide +kernel

theorem ok_root_4_5_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r suffix4762 = some suffix4795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4795
  | decide +kernel

theorem ok_root_4_5_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix4795 = some suffix4815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4815
  | decide +kernel

theorem ok_root_4_5_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix4815 = some suffix4848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4848
  | decide +kernel

theorem ok_root_4_5_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix4848 = some suffix4858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4858
  | decide +kernel

theorem ok_root_4_5_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix4858 = some suffix4881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4881
  | decide +kernel

theorem ok_root_4_5_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix4881 = some suffix4914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4914
  | decide +kernel

theorem ok_root_4_5_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix4914 = some suffix4947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4947
  | decide +kernel

theorem ok_root_4_5_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix4947 = some suffix4971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix4971
  | decide +kernel

theorem ok_root_4_5_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix4971 = some suffix5004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix5004
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
