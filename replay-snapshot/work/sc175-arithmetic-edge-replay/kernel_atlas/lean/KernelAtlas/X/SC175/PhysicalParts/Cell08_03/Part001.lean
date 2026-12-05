import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_03.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_1.l suffix885 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_1.l ([0, 13, 1, 13, 13, 13, 13, 1, 2393680791991861558, 2146492758751612934, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_8_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_1.r suffix896 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_0.l T5_1.r ([1966036576607617030] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_8_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_1.l suffix897 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_1.l ([2379417926640968678] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_8_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_1.r suffix898 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_8_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_1.l suffix898 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_1.l ([0, 13, 13, 520759274204186970, 1488637404262987178, 1218843819491423150, 13, 1025144573995939738, 665252522481710730, 1389593250803816274, 1151192887651882562, 1367510987524212054, 655489246829668706, 13, 13, 106384343012133658, 7577512844593842, 13, 13, 0, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 307, 1183, 1183, 1183, 1183, 1183, 1183, 307, 307, 1183, 1183, 1183, 307, 1183, 1183, 1422385414296342554, 13, 2187381624114610586, 0, 1183, 754902173714721130, 13, 13, 673890062490864138, 1183, 1183, 1183, 1183, 215, 800157797436266698, 1173490579736123634, 1043070865546238114, 1183, 1183, 1183, 1183, 340667807969332026, 7700451192228714, 13, 322574425011170122, 215, 1183, 1183, 1183, 215, 215, 215, 215, 896215880945685178, 1200196102333933722, 1625262901026591430] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_8_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_1.r suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_0.l T5_1.r ([954762865625043170] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_8_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_1.l suffix984 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_1.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_8_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_1.r suffix987 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.l T3_8.r T4_0.r T5_1.r ([2025863365838770670] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_8_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_1.l suffix988 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_1.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_1.r suffix990 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_0.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_1.l suffix990 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_1.r suffix990 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_8_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_1.l suffix990 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_1.l ([0, 1, 1489059092742206842, 1282425621971743534, 1803959411915715922, 1, 2011590792568418974, 0, 1183, 1183, 1183, 1183, 1183, 215, 1183, 1183, 1183, 307, 1183, 1183, 215, 307, 1183, 1183, 1183, 1183, 1183, 215, 215, 215, 215, 2353732067633025030, 2622621101317190438, 1, 0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 783053820325229118, 1776665401555654106, 1561143599045309150, 2965755320740687878, 1, 1, 2083630751479230910, 2327312177540304902, 2479297037292278294, 2614975892614115334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_8_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_1.r suffix1067 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_0.l T5_1.r ([0, 1, 1008804204870373574, 1462947625173471238, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_8_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_1.l suffix1073 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_1.l ([0, 2154475438161892834, 2073832857510523838, 2776007173534741094, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_8_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_1.r suffix1078 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.l T2_3.r T3_8.r T4_0.r T5_1.r ([2948748578213298182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_8_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_1.l suffix1079 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_1.l ([0, 13, 2081525042747750970, 1847650124004997642, 13, 3625406133656167626, 4003708468846551574, 0, 1183, 13, 307, 307, 1183, 1183, 1183, 307, 307, 307, 1183, 1183, 13, 307, 307, 307, 13, 13, 307, 307, 307, 307, 1183, 1183, 2132577568158314522, 13, 3071877156403627594, 2477674092472310706, 2325180106349222642, 3661434347301033874, 3323664710364101018, 3135453836550871202, 3278628833708292514, 3368850257365440826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_8_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_1.r suffix1121 = some suffix1122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_0.l T5_1.r ([2105551311054409958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1122
  | decide +kernel

theorem ok_root_8_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_1.l suffix1122 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_1.l ([2756985822452217586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

theorem ok_root_8_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_1.r suffix1123 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

theorem ok_root_8_0_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix1124 = some suffix1125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.l ([1060056749833292794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1125
  | decide +kernel

theorem ok_root_8_0_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix1125 = some suffix1126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.r ([574107795348462694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1126
  | decide +kernel

theorem ok_root_8_0_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix1126 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_8_0_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix1127 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_8_0_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix1128 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.l ([7076419261074774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_8_0_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix1129 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.r ([7436518617582790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_8_0_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix1130 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_8_0_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix1131 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.r ([493245311524641998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_8_0_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix1132 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.l ([0, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 307, 307, 307, 1183, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_8_0_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix1165 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.r ([0, 307, 1183, 307, 307, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 307, 307, 1183, 1141314139214323286, 307, 307, 307, 307, 307, 307, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_8_0_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix1194 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.l ([0, 1183, 1183, 1183, 1183, 1183, 1183, 13, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_0_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix1211 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.r ([2195984203710497526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_0_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix1212 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.l ([0, 1183, 307, 1183, 1183, 7392759885737174, 7603471417314446, 13, 7278582600699190, 307, 307, 1183, 1183, 215, 215, 215, 215, 307, 307, 1183, 1183, 7234301965618742, 7480146375773694, 195919774261767870, 7076135751167750, 307, 307, 1183, 307, 7234473353645486, 307, 1183, 1183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_8_0_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix1245 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.r ([0, 307, 1183, 7822957567077462, 7541993431313638, 307, 307, 1183, 1183, 307, 8354425691474690, 1183, 8073551687142242, 307, 307, 1183, 79326549454757886, 307, 7392263056469694, 307, 307, 307, 307, 307, 307, 1183, 7941190453382606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_8_0_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix1272 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.l ([0, 1183, 1183, 13, 13, 1183, 1183, 1183, 1183, 1183, 1183, 13, 13, 13, 1183, 13, 13, 1183, 1183, 13, 1183, 13, 1183, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_8_0_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix1297 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.r ([0, 1183, 13, 1183, 1183, 1183, 1183, 7638964968229866, 13, 13, 5, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_8_0_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix1316 = some suffix1317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.l ([1604675079633902910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1317
  | decide +kernel

theorem ok_root_8_0_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix1317 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.l T5_1.l.r ([1569191035135859790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_8_0_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix1318 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_8_0_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix1319 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.l T4_0.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_8_0_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix1319 = some suffix1320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.l ([357969879904558958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1320
  | decide +kernel

theorem ok_root_8_0_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix1320 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.l T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_8_0_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix1321 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_8_0_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix1322 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.l T3_8.r.r T4_0.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_8_0_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix1322 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.l ([0, 307, 307, 13, 13, 307, 307, 13, 1829454881518263918, 307, 307, 1183, 307, 307, 307, 1183, 307, 307, 307, 13, 5, 307, 307, 5, 5, 307, 307, 3170542219555789862, 307, 307, 307, 2612544457723092294, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_8_0_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix1355 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.l T5_1.l.r ([0, 307, 5, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 5, 307, 307, 307, 307, 307, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_8_0_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix1379 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.l ([2774314125847747570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_8_0_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix1380 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.l T4_0.l.r T5_1.l.r ([2577078490683677394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_8_0_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix1381 = some suffix1414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.l ([0, 307, 307, 1077613751680983014, 987884352014663678, 16021513711779838, 307, 447822063744016382, 5, 307, 307, 1183, 307, 307, 307, 564713566969421766, 439008052470366206, 1262717720542060342, 307, 5, 5, 574185981075496958, 5, 5, 5, 307, 307, 1946486761781730974, 307, 682158040052678654, 307, 1158897889456513022, 1244870237438877470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1414
  | decide +kernel

theorem ok_root_8_0_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix1414 = some suffix1437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.l T5_1.l.r ([0, 307, 5, 307, 5, 307, 307, 307, 307, 307, 307, 307, 307, 307, 5, 307, 307, 307, 307, 307, 307, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1437
  | decide +kernel

theorem ok_root_8_0_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix1437 = some suffix1438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.l ([1694417784999681478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1438
  | decide +kernel

theorem ok_root_8_0_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix1438 = some suffix1439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.l.r T3_8.r.r T4_0.l.r T5_1.l.r ([1641143337756925078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1439
  | decide +kernel

theorem ok_root_8_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_1.l suffix1123 = some suffix1439 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.l T3_8.r T4_0.l T5_1.l suffix1124 = some suffix1439
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1125)
            · exact ok_root_8_0_1_b20_b0
            · exact ok_root_8_0_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
            · exact ok_root_8_0_1_b20_b2
            · exact ok_root_8_0_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_8_0_1_b20_b4
            · exact ok_root_8_0_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_8_0_1_b20_b6
            · exact ok_root_8_0_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1165)
            · exact ok_root_8_0_1_b20_b8
            · exact ok_root_8_0_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_8_0_1_b20_b10
            · exact ok_root_8_0_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_8_0_1_b20_b12
            · exact ok_root_8_0_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_8_0_1_b20_b14
            · exact ok_root_8_0_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
            · exact ok_root_8_0_1_b20_b16
            · exact ok_root_8_0_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_8_0_1_b20_b18
            · exact ok_root_8_0_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_8_0_1_b20_b20
            · exact ok_root_8_0_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_8_0_1_b20_b22
            · exact ok_root_8_0_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_8_0_1_b20_b24
            · exact ok_root_8_0_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
            · exact ok_root_8_0_1_b20_b26
            · exact ok_root_8_0_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
            · exact ok_root_8_0_1_b20_b28
            · exact ok_root_8_0_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
            · exact ok_root_8_0_1_b20_b30
            · exact ok_root_8_0_1_b20_b31

theorem ok_root_8_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_1.r suffix1439 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_0.l T5_1.r ([0, 872469988340930250, 1830269044360845138, 639510218157921142, 7806418866756330, 2110052840197069290, 5, 1097481726914993130, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_1.l suffix1448 = some suffix1457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_1.l ([0, 13, 13, 13, 2250374844183348446, 13, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1457
  | decide +kernel

theorem ok_root_8_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_1.r suffix1457 = some suffix1458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_0.r T5_1.r ([2137758281421034550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1458
  | decide +kernel

theorem ok_root_8_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_1.l suffix1458 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_1.l ([0, 1, 0, 1183, 307, 307, 1183, 1183, 1183, 307, 1183, 4156830322498962506, 307, 307, 307, 1183, 1183, 1, 1, 307, 307, 1183, 1183, 2825994608861216774, 3832571870530683734, 1, 3833990846566129670, 1, 4228887492471055402, 4147822802366240066, 4049745257763157002, 3760513590194472682, 4264916435845346562, 4607664214605914366, 4491567847635116038, 4345981176848794454, 4607787265678688526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_8_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_1.r suffix1495 = some suffix1496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_0.l T5_1.r ([3114215686945304582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1496
  | decide +kernel

theorem ok_root_8_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_1.l suffix1496 = some suffix1497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_1.l ([3616786323531653462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1497
  | decide +kernel

theorem ok_root_8_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_1.r suffix1497 = some suffix1497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1497
  | decide +kernel

theorem ok_root_8_0_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l suffix1498 = some suffix1531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l ([0, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 307, 307, 1183, 1183, 215, 215, 215, 215, 307, 307, 1183, 307, 307, 307, 1183, 307, 307, 307, 1183, 307, 307, 307, 1183, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1531
  | decide +kernel

theorem ok_root_8_0_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r suffix1531 = some suffix1562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r ([0, 307, 307, 1183, 1183, 307, 307, 307, 1183, 307, 1183, 307, 307, 1183, 1183, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1562
  | decide +kernel

theorem ok_root_8_0_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l suffix1562 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l ([0, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_8_0_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r suffix1587 = some suffix1604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r ([0, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183, 1183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1604
  | decide +kernel

theorem ok_root_8_0_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l suffix1604 = some suffix1637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l ([0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1637
  | decide +kernel

theorem ok_root_8_0_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r suffix1637 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r ([0, 215, 307, 215, 1183, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 307, 307, 215, 307, 215, 307, 215, 215, 215, 307, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_8_0_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l suffix1670 = some suffix1703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l ([0, 215, 215, 1183, 1183, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 1183, 215, 1183, 1183, 215, 215, 13, 215, 215, 215, 1183, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1703
  | decide +kernel

theorem ok_root_8_0_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r suffix1703 = some suffix1736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r ([0, 215, 1183, 1183, 1183, 215, 215, 215, 1183, 215, 215, 215, 1183, 215, 215, 215, 215, 1183, 1183, 1183, 1183, 215, 215, 215, 1183, 215, 215, 215, 1183, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1736
  | decide +kernel

theorem ok_root_8_0_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l suffix1736 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l ([0, 1183, 1183, 1183, 215, 215, 215, 215, 1, 1, 1, 1, 215, 4256902823803990022, 307, 1183, 1183, 307, 307, 1183, 215, 1, 1, 1, 1, 3771292131490426886, 3726756637100306438, 4121891763419172870, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_8_0_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r suffix1765 = some suffix1776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r ([0, 307, 215, 307, 1183, 307, 307, 307, 307, 307, 1183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1776
  | decide +kernel

theorem ok_root_8_0_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l suffix1776 = some suffix1777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l ([3986467849755430918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1777
  | decide +kernel

theorem ok_root_8_0_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r suffix1777 = some suffix1782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r ([0, 1183, 1183, 1183, 1183] ++ tail) = some tail from by
      intro tail
      rfl) suffix1782
  | decide +kernel

theorem ok_root_8_0_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l suffix1782 = some suffix1815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l ([0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1815
  | decide +kernel

theorem ok_root_8_0_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r suffix1815 = some suffix1846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r ([0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1846
  | decide +kernel

theorem ok_root_8_0_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l suffix1846 = some suffix1879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l ([0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1879
  | decide +kernel

theorem ok_root_8_0_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r suffix1879 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r ([0, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
