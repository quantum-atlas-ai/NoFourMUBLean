import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_01.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_10.l T5_3.l suffix3527 = some suffix3528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_10.l T5_3.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3528
  | decide +kernel

theorem ok_root_8_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_10.l T5_3.r suffix3528 = some suffix3528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3528
  | decide +kernel

theorem ok_root_8_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_10.r T5_3.l suffix3528 = some suffix3528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3528
  | decide +kernel

theorem ok_root_8_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_10.r T5_3.r suffix3528 = some suffix3528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3528
  | decide +kernel

theorem ok_root_8_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_10.l T5_3.l suffix3528 = some suffix3538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_10.l T5_3.l ([0, 9, 2561153539084183442, 2480708500983366470, 1858803206527051106, 2993323645802619774, 2543741088831898834, 3408415243575534206, 2030032067875694266, 3137641143774315706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3538
  | decide +kernel

theorem ok_root_8_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_10.l T5_3.r suffix3538 = some suffix3539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_10.l T5_3.r ([3619359178823094846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3539
  | decide +kernel

theorem ok_root_8_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_10.r T5_3.l suffix3539 = some suffix3552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_10.r T5_3.l ([0, 2101153522460658226, 1586942721163127998, 970670851381086522, 1097088300002241114, 0, 13, 1067, 13, 3442372991713974274, 348426435492081158, 2091002832525900626, 1318533798574835578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3552
  | decide +kernel

theorem ok_root_8_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_10.r T5_3.r suffix3552 = some suffix3553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_10.r T5_3.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3553
  | decide +kernel

theorem ok_root_8_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_10.l T5_3.l suffix3553 = some suffix3554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_10.l T5_3.l ([1218702370687012870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3554
  | decide +kernel

theorem ok_root_8_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_10.l T5_3.r suffix3554 = some suffix3554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3554
  | decide +kernel

theorem ok_root_8_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_10.r T5_3.l suffix3554 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_10.r T5_3.l ([6266518324344706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_8_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_10.r T5_3.r suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_8_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_10.l T5_3.l suffix3555 = some suffix3703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_10.l T5_3.l ([0, 1841795247705018558, 2768903581815283718, 539894830977463118, 0, 271, 271, 271, 271, 271, 271, 2012861342677996286, 3012564291491766278, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 1382603359100670982, 271, 271, 271, 271, 271, 271, 271, 271, 271, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 1143833371734962198, 2210439022246907910, 125298654121554942, 1228549235745976326, 1319552569701036542, 2327937137983340550, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 1346188173871477858, 2291953493007073646, 441351243416064846, 1526613685969367046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3703
  | decide +kernel

theorem ok_root_8_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_10.l T5_3.r suffix3703 = some suffix3742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_10.l T5_3.r ([0, 3335535430901202950, 3592904155931975686, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 2497988204211666950, 2975892732421382150, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 3461670675307536390, 2579717127634550790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3742
  | decide +kernel

theorem ok_root_8_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_10.r T5_3.l suffix3742 = some suffix3884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_10.r T5_3.l ([0, 7102017339349162, 0, 271, 271, 6336444434828130, 0, 271, 271, 7461527753267682, 115110067684608498, 1067, 271, 1067, 1067, 271, 271, 21, 271, 271, 271, 1067, 271, 603480726653596850, 271, 756129151381992706, 693552607523362106, 1067, 8600758345537394, 864224209682720186, 271, 271, 21, 1067, 271, 21, 1067, 0, 271, 1091639122161629062, 271, 271, 1067, 1067, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 2525239555541853362, 271, 271, 271, 271, 271, 271, 6485926392491062, 0, 2378463551116778418, 2504467583751871598, 3423597336817834450, 4617646613811014, 1067, 1067, 21, 2155012000903727074, 1067, 1067, 7162667327707186, 6961280681710874, 0, 271, 271, 271, 271, 271, 1067, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 21, 0, 21, 653030019435269534, 1067, 271, 1067, 271, 271, 1067, 1067, 271, 89543552663877322, 1435847832562361350, 21, 610752317584697394, 8082004305770218, 8725248123417158, 7330535855556562] ++ tail) = some tail from by
      intro tail
      rfl) suffix3884
  | decide +kernel

theorem ok_root_8_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_10.r T5_3.r suffix3884 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_10.r T5_3.r ([0, 0, 271, 271, 271, 271, 271, 271, 2559091321411606898, 1632312970394894582, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 3627416401528606910, 0, 1067, 271, 1067, 271, 1940127614557782022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_10.l T5_3.l suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_10.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_10.l T5_3.r suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_10.r T5_3.l suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_10.r T5_3.r suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_10.l T5_3.l suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_10.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_10.l T5_3.r suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_10.r T5_3.l suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_10.r T5_3.r suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_10.l T5_3.l suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_10.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_10.l T5_3.r suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_10.r T5_3.l suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_10.r T5_3.r suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_10.l T5_3.l suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_10.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_10.l T5_3.r suffix3922 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_8_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_10.r T5_3.l suffix3922 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_10.r T5_3.l ([7770717889177346] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_8_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_10.r T5_3.r suffix3923 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_8_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add T4_10.v).add T5_3.v) T1_3 T2_1 T3_8 T4_10 T5_3 suffix3526 = some suffix3923 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_1 T3_8 T4_10 T5_3 suffix3527 = some suffix3923
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_8_10_3_b0
            · exact ok_root_8_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_8_10_3_b2
            · exact ok_root_8_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
            · exact ok_root_8_10_3_b4
            · exact ok_root_8_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
            · exact ok_root_8_10_3_b6
            · exact ok_root_8_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
            · exact ok_root_8_10_3_b8
            · exact ok_root_8_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
            · exact ok_root_8_10_3_b10
            · exact ok_root_8_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
            · exact ok_root_8_10_3_b12
            · exact ok_root_8_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
            · exact ok_root_8_10_3_b14
            · exact ok_root_8_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b16
            · exact ok_root_8_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b18
            · exact ok_root_8_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b20
            · exact ok_root_8_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b22
            · exact ok_root_8_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b24
            · exact ok_root_8_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b26
            · exact ok_root_8_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b28
            · exact ok_root_8_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3923)
            · exact ok_root_8_10_3_b30
            · exact ok_root_8_10_3_b31

theorem ok_root_8_10_4 : run_root_8_10 T5_4 suffix3923 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10_5 : run_root_8_10 T5_5 suffix3924 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10_6 : run_root_8_10 T5_6 suffix3924 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10_7 : run_root_8_10 T5_7 suffix3924 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10_8 : run_root_8_10 T5_8 suffix3924 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10_9 : run_root_8_10 T5_9 suffix3924 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10_10 : run_root_8_10 T5_10 suffix3924 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10_11 : run_root_8_10 T5_11 suffix3924 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix3495 = some suffix3924 := by
  have h12 : allH [] run_root_8_10 suffix3924 = some suffix3924 := rfl
  have h11 := prepend (f := run_root_8_10) ok_root_8_10_11 h12
  have h10 := prepend (f := run_root_8_10) ok_root_8_10_10 h11
  have h9 := prepend (f := run_root_8_10) ok_root_8_10_9 h10
  have h8 := prepend (f := run_root_8_10) ok_root_8_10_8 h9
  have h7 := prepend (f := run_root_8_10) ok_root_8_10_7 h8
  have h6 := prepend (f := run_root_8_10) ok_root_8_10_6 h7
  have h5 := prepend (f := run_root_8_10) ok_root_8_10_5 h6
  have h4 := prepend (f := run_root_8_10) ok_root_8_10_4 h5
  have h3 := prepend (f := run_root_8_10) ok_root_8_10_3 h4
  have h2 := prepend (f := run_root_8_10) ok_root_8_10_2 h3
  have h1 := prepend (f := run_root_8_10) ok_root_8_10_1 h2
  have h0 := prepend (f := run_root_8_10) ok_root_8_10_0 h1
  exact h0

theorem ok_root_8_11 : run_root_8 T4_11 suffix3924 = some suffix3931 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 6239931939089782, 0, 131761072709898078, 0, 49829865227390966, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3931
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3460 = some suffix3931 := by
  have h12 : allH [] run_root_8 suffix3931 = some suffix3931 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_9.v).add v.v) T1_3 T2_1 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix3931 = some suffix3942 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([6504013211372830, 1993444021321603762, 0, 0, 5505621926202306, 112598338191002942, 5408924839701510, 1576267761064914078, 409835947604847990, 0, 5532318339870318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3942
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix3942 = some suffix3948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([5329821271362998, 0, 5747411991653258, 5642030506298354, 0, 6310258186554314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3948
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix3948 = some suffix3949 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([6749604206766714] ++ tail) = some tail from by
      intro tail
      rfl) suffix3949
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix3949 = some suffix3949 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3949
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix3949 = some suffix3951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([3263999330100449694, 2750127297319927814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3951
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix3951 = some suffix3951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3951
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix3951 = some suffix3951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3951
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix3951 = some suffix3951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3951
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix3951 = some suffix3951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3951
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix3951 = some suffix3959 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([0, 2084425410613839882, 0, 2921572510071777162, 2958467181088285566, 3593017676569427974, 3030401131607115698, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3959
  | decide +kernel

noncomputable def run_root_9_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_9.v).add T4_10.v).add v.v) T1_3 T2_1 T3_9 T4_10 v

theorem ok_root_9_10_0 : run_root_9_10 T5_0 suffix3959 = some suffix3959 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3959
  | decide +kernel

theorem ok_root_9_10_1 : run_root_9_10 T5_1 suffix3959 = some suffix3959 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3959
  | decide +kernel

theorem ok_root_9_10_2 : run_root_9_10 T5_2 suffix3959 = some suffix3990 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_2 ([0, 0, 9, 9, 1336731940080478538, 1498922910338214378, 0, 1291111652160236426, 188059274821020790, 7057542855855518, 503495691812220110, 836762515208203726, 0, 1373366988913784570, 197945138486040938, 1544477171726211098, 531255199318473314, 738587393094719138, 8450186049034490, 8775211780241946, 0, 7742890813102922, 21, 8037310603058230, 7276569574591694, 7610417525652098, 7830019094453050, 8345791889791370, 1062574221842590798, 8169501323816206, 7840326306515626] ++ tail) = some tail from by
      intro tail
      rfl) suffix3990
  | decide +kernel

theorem ok_root_9_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.l T4_10.l T5_3.l suffix3991 = some suffix4008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.l T4_10.l T5_3.l ([0, 2570257314973395050, 3380712378231904082, 9, 3317820244269258826, 2579760905074058786, 3354345436429517922, 1845230551525235042, 3227933004035511834, 9, 3282270061226837482, 2219349909840799970, 3182989091860461450, 2102344327704577714, 2813878417032267034, 9, 2795846271717754466] ++ tail) = some tail from by
      intro tail
      rfl) suffix4008
  | decide +kernel

theorem ok_root_9_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.l T4_10.l T5_3.r suffix4008 = some suffix4011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.l T4_10.l T5_3.r ([0, 3925515992385508634, 3745450914429802130] ++ tail) = some tail from by
      intro tail
      rfl) suffix4011
  | decide +kernel

theorem ok_root_9_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.l T4_10.r T5_3.l suffix4011 = some suffix4057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.l T4_10.r T5_3.l ([0, 2146470976321190666, 3028745512703719786, 1632268988380388702, 2685821030739508082, 2173729836668631930, 2992954201463593506, 1291050723753651050, 0, 643, 13, 3609006049169774626, 643, 643, 643, 3699051361657165818, 643, 643, 643, 3735036255478486994, 643, 643, 643, 643, 3520561461343204498, 3363194958953575302, 13, 3173335689677469106, 3354266924443669494, 3853528766983042114, 3164381266922034730, 3762841048414516738, 420800688685387582, 2217349912612568070, 1498471066892536854, 2785955752903244354, 592350736118865918, 2289732798816197734, 1489731968087238754, 2435339086422238930, 413112756516981594, 1894225434607819114, 1615894158505863474, 2471455663957407754, 674484022106885106, 1966502930828335698] ++ tail) = some tail from by
      intro tail
      rfl) suffix4057
  | decide +kernel

theorem ok_root_9_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.l T4_10.r T5_3.r suffix4057 = some suffix4064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.l T4_10.r T5_3.r ([0, 3442909321401210818, 3064052618964769218, 3316993009244969090, 3001257113268787706, 3299709158068205274, 2911845316619671754] ++ tail) = some tail from by
      intro tail
      rfl) suffix4064
  | decide +kernel

theorem ok_root_9_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.r T4_10.l T5_3.l suffix4064 = some suffix4067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.r T4_10.l T5_3.l ([0, 2264464907742800282, 3111036827600394410] ++ tail) = some tail from by
      intro tail
      rfl) suffix4067
  | decide +kernel

theorem ok_root_9_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.r T4_10.l T5_3.r suffix4067 = some suffix4068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.r T4_10.l T5_3.r ([3119801834445740410] ++ tail) = some tail from by
      intro tail
      rfl) suffix4068
  | decide +kernel

theorem ok_root_9_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.r T4_10.r T5_3.l suffix4068 = some suffix4069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.r T4_10.r T5_3.l ([1678865964319382926] ++ tail) = some tail from by
      intro tail
      rfl) suffix4069
  | decide +kernel

theorem ok_root_9_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.r T4_10.r T5_3.r suffix4069 = some suffix4070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.r T4_10.r T5_3.r ([2533964327514282570] ++ tail) = some tail from by
      intro tail
      rfl) suffix4070
  | decide +kernel

theorem ok_root_9_10_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix4071 = some suffix4072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l ([2138917868311119074] ++ tail) = some tail from by
      intro tail
      rfl) suffix4072
  | decide +kernel

theorem ok_root_9_10_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix4072 = some suffix4073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r ([3084665642505183798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4073
  | decide +kernel

theorem ok_root_9_10_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix4073 = some suffix4106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l ([0, 271, 271, 643, 271, 643, 643, 643, 643, 271, 271, 271, 271, 1067, 271, 643, 271, 1850977651577156534, 271, 1067, 1067, 1868983176667378738, 1067, 1067, 1067, 271, 271, 1067, 271, 1067, 1067, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix4106
  | decide +kernel

theorem ok_root_9_10_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix4106 = some suffix4139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r ([0, 271, 271, 271, 271, 643, 643, 643, 643, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 1067, 3647440206641340782, 1067, 1067, 271, 271, 271, 271, 271, 271, 271, 271] ++ tail) = some tail from by
      intro tail
      rfl) suffix4139
  | decide +kernel

theorem ok_root_9_10_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix4139 = some suffix4140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l ([2228954444557969010] ++ tail) = some tail from by
      intro tail
      rfl) suffix4140
  | decide +kernel

theorem ok_root_9_10_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix4140 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r ([3084603807860761706] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_9_10_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix4141 = some suffix4172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l ([0, 643, 643, 643, 643, 1805941268756252114, 643, 643, 643, 1067, 643, 643, 643, 1364587947306145330, 1067, 1067, 643, 9, 2427253960787616734, 1481682267384460690, 1067, 9, 9, 2175034755109029146, 1526717911722718450, 1067, 1067, 1067, 2058143028353049674, 1098875732449801826, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix4172
  | decide +kernel

theorem ok_root_9_10_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix4172 = some suffix4205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 1067, 643, 643, 3003556834387616502, 3611384952623792662, 643, 1067, 2976517580012798862, 3566331295444525750, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix4205
  | decide +kernel

theorem ok_root_9_10_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix4205 = some suffix4206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l ([1508703410377413638] ++ tail) = some tail from by
      intro tail
      rfl) suffix4206
  | decide +kernel

theorem ok_root_9_10_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix4206 = some suffix4207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r ([2472474323373113550] ++ tail) = some tail from by
      intro tail
      rfl) suffix4207
  | decide +kernel

theorem ok_root_9_10_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix4207 = some suffix4240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l ([0, 271, 271, 271, 271, 1067, 271, 1067, 271, 271, 271, 271, 271, 1067, 271, 1067, 271, 271, 271, 271, 271, 1067, 271, 1067, 271, 271, 271, 271, 271, 765582482698401074, 271, 1067, 271] ++ tail) = some tail from by
      intro tail
      rfl) suffix4240
  | decide +kernel

theorem ok_root_9_10_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix4240 = some suffix4273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r ([0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271] ++ tail) = some tail from by
      intro tail
      rfl) suffix4273
  | decide +kernel

theorem ok_root_9_10_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix4273 = some suffix4274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l ([1679839886912476610] ++ tail) = some tail from by
      intro tail
      rfl) suffix4274
  | decide +kernel

theorem ok_root_9_10_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix4274 = some suffix4275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r ([2580560413681312550] ++ tail) = some tail from by
      intro tail
      rfl) suffix4275
  | decide +kernel

theorem ok_root_9_10_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix4275 = some suffix4306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l ([0, 1067, 1067, 1067, 643, 927738242663265946, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 684332400527800082, 1067, 1067, 1067, 1152918722054894922, 1067, 1067, 1067, 1067, 1067, 1067, 17, 1067, 1067, 1067, 1067, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix4306
  | decide +kernel

theorem ok_root_9_10_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix4306 = some suffix4339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r ([0, 1067, 1067, 643, 271, 1067, 11, 643, 643, 1067, 11, 271, 271, 11, 11, 1067, 11, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 271, 1067, 1067, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix4339
  | decide +kernel

theorem ok_root_9_10_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix4339 = some suffix4339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4339
  | decide +kernel

theorem ok_root_9_10_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix4339 = some suffix4340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r ([2814370474256269902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4340
  | decide +kernel

theorem ok_root_9_10_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix4340 = some suffix4341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l ([1526296746960668114] ++ tail) = some tail from by
      intro tail
      rfl) suffix4341
  | decide +kernel

theorem ok_root_9_10_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix4341 = some suffix4342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r ([2399969257621422982] ++ tail) = some tail from by
      intro tail
      rfl) suffix4342
  | decide +kernel

theorem ok_root_9_10_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix4342 = some suffix4342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4342
  | decide +kernel

theorem ok_root_9_10_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix4342 = some suffix4342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4342
  | decide +kernel

theorem ok_root_9_10_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix4342 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l ([1661378141344048914] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_01
