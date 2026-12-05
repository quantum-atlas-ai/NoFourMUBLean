import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_11.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_8_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r suffix1728 = some suffix1761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 1095, 155, 1095, 155, 1095, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1761
  | decide +kernel

theorem ok_root_8_3_8_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l suffix1761 = some suffix1793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l ([0, 155, 155, 1, 155, 155, 155, 4608951257609101398, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1, 3691465162682073486, 1095, 155, 1095, 1095, 1095, 155, 1095, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1793
  | decide +kernel

theorem ok_root_8_3_8_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r suffix1793 = some suffix1826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 1095, 1095, 2597912887295673166, 155, 155, 3128867052755157790, 2624776155615798378, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1826
  | decide +kernel

theorem ok_root_8_3_8_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l suffix1826 = some suffix1858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l ([0, 155, 155, 155, 155, 5, 155, 4094315189736839386, 155, 155, 155, 155, 155, 155, 155, 155, 155, 3680876097534212290, 1095, 3996338718121793090, 1095, 5, 9, 3433626336521001218, 1095, 155, 1095, 155, 3536299870103017922, 2973996077314742970, 4130660242595903434, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1858
  | decide +kernel

theorem ok_root_8_3_8_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r suffix1858 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 5, 155, 155, 5, 5, 5, 5, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_8_3_8_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l suffix1891 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l ([0, 155, 155, 4608485386985390734, 155, 4571669984220321466, 155, 4608032740532442282, 4401319697086985522, 155, 155, 155, 155, 155, 155, 4607822020553589826, 155, 4284814955381990326, 3772081441757955226, 4537262447162802470, 3898305290484621998, 4185287661051352562, 3717519835086378698, 3996927360570156154, 1095, 155, 4609082924394815606, 155, 4428126069744940346, 155, 4608564350210589390, 4203899558231860102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_8_3_8_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r suffix1923 = some suffix1956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 3245723148873466946, 2687633036620490122, 3182250782679046082, 2516342319763740882, 3443564873547769226, 2804502326903432906, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1956
  | decide +kernel

theorem ok_root_8_3_8_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l suffix1956 = some suffix1989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 1095, 155, 155, 155, 155, 155, 155, 155, 111, 155, 1095, 155, 111, 111, 111, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1989
  | decide +kernel

theorem ok_root_8_3_8_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r suffix1989 = some suffix2022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2022
  | decide +kernel

theorem ok_root_8_3_8_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l suffix2022 = some suffix2053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 155, 155, 155, 155, 1095, 155, 1095, 155, 155, 155, 155, 1095, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2053
  | decide +kernel

theorem ok_root_8_3_8_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r suffix2053 = some suffix2086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2086
  | decide +kernel

theorem ok_root_8_3_8_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l suffix2086 = some suffix2119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 111, 111, 111, 155, 111, 111, 111, 155, 1095, 155, 155, 155, 3608014802951084474, 155, 4436360097576310618, 155, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix2119
  | decide +kernel

theorem ok_root_8_3_8_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r suffix2119 = some suffix2152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2152
  | decide +kernel

theorem ok_root_8_3_8_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l suffix2152 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 4599856277720580102, 155, 4607901022492120202, 155, 4608344864178324062, 155, 155, 155, 4482596072285691910, 155, 4607637646096827426, 155, 4608129797633868278, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

theorem ok_root_8_3_8_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r suffix2185 = some suffix2218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2218
  | decide +kernel

theorem ok_root_8_3_8_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l suffix2218 = some suffix2219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.l ([2638469336977051654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2219
  | decide +kernel

theorem ok_root_8_3_8_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r suffix2219 = some suffix2244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.l T5_8.r.r ([0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2244
  | decide +kernel

theorem ok_root_8_3_8_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l suffix2244 = some suffix2245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.l ([3363260941656891534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2245
  | decide +kernel

theorem ok_root_8_3_8_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r suffix2245 = some suffix2246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.l T4_3.r.r T5_8.r.r ([2462945636071744446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2246
  | decide +kernel

theorem ok_root_8_3_8_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l suffix2246 = some suffix2247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.l ([3119288872811788002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2247
  | decide +kernel

theorem ok_root_8_3_8_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r suffix2247 = some suffix2248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.l T5_8.r.r ([1832582426695194914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2248
  | decide +kernel

theorem ok_root_8_3_8_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l suffix2248 = some suffix2249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.l ([3583449140804838110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2249
  | decide +kernel

theorem ok_root_8_3_8_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r suffix2249 = some suffix2250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.l T3_8.r.r T4_3.r.r T5_8.r.r ([2534695367251649978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2250
  | decide +kernel

theorem ok_root_8_3_8_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l suffix2250 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.l ([0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 111, 111, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_8_3_8_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r suffix2281 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.l T5_8.r.r ([0, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_8_3_8_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l suffix2314 = some suffix2331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.l ([0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2331
  | decide +kernel

theorem ok_root_8_3_8_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r suffix2331 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.l T4_3.r.r T5_8.r.r ([0, 1095, 1095, 1095, 1095, 155, 155, 155, 155, 1095, 155, 1095, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_8_3_8_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l suffix2364 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.l ([0, 1095, 1095, 1095, 1095, 3464527822905678154, 1095, 3924043968874526378, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 1095, 1095, 1095, 9, 9, 1095, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_8_3_8_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r suffix2396 = some suffix2429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.l T5_8.r.r ([0, 1095, 1095, 155, 155, 1095, 1095, 155, 155, 1095, 155, 155, 155, 111, 1095, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2429
  | decide +kernel

theorem ok_root_8_3_8_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l suffix2429 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.l ([0, 1095, 1095, 1, 1095, 4248601689517589462, 1095, 4537157031485505782, 3772274869670879894, 1095, 155, 1095, 1095, 111, 1095, 4608977534462173238, 1095, 1095, 1095, 1095, 9, 1095, 3200739929065849782, 1095, 1095, 1095, 1095, 4042060096687612566, 1095, 1, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_8_3_8_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r suffix2460 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_11.r.r T3_8.r.r T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_8_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_11.r T3_8.r T4_3.r T5_8.r suffix1694 = some suffix2493 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_11.r T3_8.r T4_3.r T5_8.r suffix1695 = some suffix2493
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_8_3_8_b15_b0
            · exact ok_root_8_3_8_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
            · exact ok_root_8_3_8_b15_b2
            · exact ok_root_8_3_8_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
            · exact ok_root_8_3_8_b15_b4
            · exact ok_root_8_3_8_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_8_3_8_b15_b6
            · exact ok_root_8_3_8_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_8_3_8_b15_b8
            · exact ok_root_8_3_8_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2053)
            · exact ok_root_8_3_8_b15_b10
            · exact ok_root_8_3_8_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_8_3_8_b15_b12
            · exact ok_root_8_3_8_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_8_3_8_b15_b14
            · exact ok_root_8_3_8_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_8_3_8_b15_b16
            · exact ok_root_8_3_8_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
            · exact ok_root_8_3_8_b15_b18
            · exact ok_root_8_3_8_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2247)
            · exact ok_root_8_3_8_b15_b20
            · exact ok_root_8_3_8_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
            · exact ok_root_8_3_8_b15_b22
            · exact ok_root_8_3_8_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_8_3_8_b15_b24
            · exact ok_root_8_3_8_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
            · exact ok_root_8_3_8_b15_b26
            · exact ok_root_8_3_8_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
            · exact ok_root_8_3_8_b15_b28
            · exact ok_root_8_3_8_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_8_3_8_b15_b30
            · exact ok_root_8_3_8_b15_b31

theorem ok_root_8_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_8.l suffix2493 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_8_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_8.r suffix2493 = some suffix2494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.l T4_3.l T5_8.r ([1769911907840431226] ++ tail) = some tail from by
      intro tail
      rfl) suffix2494
  | decide +kernel

theorem ok_root_8_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_8.l suffix2494 = some suffix2494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2494
  | decide +kernel

theorem ok_root_8_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_8.r suffix2494 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.l T4_3.r T5_8.r ([2670630635170963494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_8_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_8.l suffix2495 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_8_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_8.r suffix2495 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.r T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_8_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_8.l suffix2495 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_8_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_8.r suffix2495 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.l T3_8.r T4_3.r T5_8.r ([2742573433779258302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_8_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_8.l suffix2496 = some suffix2497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_8.l ([2462188141009985542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2497
  | decide +kernel

theorem ok_root_8_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_8.r suffix2497 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.l T4_3.l T5_8.r ([0, 1175436705094747146, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_8_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_8.l suffix2500 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_8_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_8.r suffix2500 = some suffix2501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.l T4_3.r T5_8.r ([1976954864795484166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2501
  | decide +kernel

theorem ok_root_8_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_8.l suffix2501 = some suffix2503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_8.l ([0, 3091908443414516510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2503
  | decide +kernel

theorem ok_root_8_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_8.r suffix2503 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.r T4_3.l T5_8.r ([0, 981781656065570586, 360284777621236130, 1705485071361776122, 180140685985659974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_8_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_8.l suffix2508 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_8.l ([0, 1, 3726686107044999934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_8_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_8.r suffix2511 = some suffix2524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_11.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_11.r T3_8.r T4_3.r T5_8.r ([0, 2508078389858788310, 1706754315141539410, 2309840840868480098, 2336668924808070610, 2346362219754824054, 1301536262274197018, 1, 2093949533605897070, 2498710826329822514, 1220471186179737626, 2975986558225810022, 2093694447197127994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2524
  | decide +kernel

theorem ok_root_8_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_11.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_1 T2_11 T3_8 T4_3 T5_8 suffix506 = some suffix2524 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_11 T3_8 T4_3 T5_8 suffix507 = some suffix2524
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix658)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

theorem ok_root_8_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_9.l suffix2525 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_9.l ([0, 17, 765608430283712946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_8_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_9.r suffix2528 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_8_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_9.l suffix2528 = some suffix2540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_9.l ([0, 17, 1994773584989161290, 2561831313793533290, 17, 2319349442550108686, 1445651364240893714, 17, 2237985556710138986, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2540
  | decide +kernel

theorem ok_root_8_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_9.r suffix2540 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.l T4_3.r T5_9.r ([1571751895689840890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_8_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_9.l suffix2541 = some suffix2542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_9.l ([1445256936227347202] ++ tail) = some tail from by
      intro tail
      rfl) suffix2542
  | decide +kernel

theorem ok_root_8_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_9.r suffix2542 = some suffix2542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2542
  | decide +kernel

theorem ok_root_8_3_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_9.l suffix2542 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_9.l ([0, 5, 2597666597038073626, 1391607903090395506, 882701488354839138, 2246711281373357714, 1571514384685983818, 1589335416262106182, 2354498605748963538, 1616348071217908266, 1526575145661728866, 2129644079223580274, 2174521746078222298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_8_3_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_9.r suffix2555 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.l T3_8.r T4_3.r T5_9.r ([1589555171289410298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_8_3_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_9.l suffix2556 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_9.l ([0, 17, 17, 8626710041545610, 180141152314485258, 17, 8926059352406210, 8275364033940314, 8662065474988602, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_8_3_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_9.r suffix2568 = some suffix2569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_3.l T5_9.r ([8916757278714522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2569
  | decide +kernel

theorem ok_root_8_3_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_9.l suffix2569 = some suffix2672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_9.l ([0, 1125896730080081266, 17, 1923033413321273894, 17, 0, 1267, 1267, 17, 1267, 1267, 683, 683, 1095, 17, 1095, 17, 155, 17, 155, 683, 17, 1095, 1095, 1095, 1095, 1095, 1095, 17, 17, 0, 17, 683, 2364385447254855822, 683, 683, 683, 683, 683, 1553738286717629246, 683, 2148213154188841094, 683, 155, 683, 683, 683, 17, 17, 17, 17, 2174970346173641558, 17, 1095, 17, 1095, 17, 1968068714489590430, 683, 1080860214568109746, 693551946651956722, 1526717448370139790, 0, 1095, 17, 1095, 17, 155, 17, 155, 683, 1095, 17, 1095, 17, 155, 8679537079478778, 155, 9004786145188034, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 8995775810865506, 1247493979855443018, 603479353391871802, 17, 17, 1751895941158241354, 17, 17, 666529516842018602, 17, 1391608563095573602, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2672
  | decide +kernel

theorem ok_root_8_3_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_9.r suffix2672 = some suffix2675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.l T4_3.r T5_9.r ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2675
  | decide +kernel

theorem ok_root_8_3_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_9.l suffix2675 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_9.l ([0, 5, 8925193658674270, 8802065268304858, 188620784892124878, 8099476968852598, 8415766825003970, 8441966100613994, 8125608019090854, 8301263340563566, 333262986466028266, 8766983925279498, 8591096935500958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel

theorem ok_root_8_3_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_9.r suffix2688 = some suffix2689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_11.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_11.r T3_8.r T4_3.l T5_9.r ([8661757092105098] ++ tail) = some tail from by
      intro tail
      rfl) suffix2689
  | decide +kernel

theorem ok_root_8_3_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.l suffix2690 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.l ([0, 155, 683, 155, 683, 155, 683, 155, 683, 155, 683, 155, 155, 155, 155, 155, 155, 1095, 17, 1095, 17, 747593405342018274, 17, 1229399142927444202, 17, 1095, 17, 155, 17, 155, 17, 155, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_8_3_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.r suffix2723 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.l T5_9.l.r ([297234188969527946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_8_3_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.l suffix2724 = some suffix2757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.l ([0, 155, 683, 683, 683, 155, 683, 155, 683, 155, 155, 155, 683, 155, 155, 155, 155, 1715682349211461098, 683, 2147808011122050162, 683, 1742545617569285906, 683, 683, 683, 155, 683, 683, 683, 155, 155, 155, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix2757
  | decide +kernel

theorem ok_root_8_3_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.r suffix2757 = some suffix2758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_11.r.l T3_8.r.l T4_3.r.r T5_9.l.r ([900716015143848050] ++ tail) = some tail from by
      intro tail
      rfl) suffix2758
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_11
