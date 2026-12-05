import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_07.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_4.l suffix2170 = some suffix2338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_4.l ([0, 4608635382147633550, 4608094508644344842, 4608653523087741086, 4607989572943008534, 4447226349944614918, 4609012700250349926, 4168047681198411782, 4590963627707183110, 21, 21, 4607532580255847366, 21, 21, 4374738695974424582, 4608362995598373150, 4608819979414270638, 0, 21, 21, 21, 4607444859809924242, 21, 21, 4545734735744585734, 4608951275988798174, 21, 21, 21, 21, 21, 21, 21, 4490096564352337642, 21, 4609346726663101514, 4563924944034648070, 4609311666270842002, 21, 21, 21, 21, 21, 9, 4104518275619891726, 4609575477835149374, 0, 21, 4609223575237681494, 4177072275640750086, 4609355488547899862, 13, 13, 3952287710755008518, 4186465674764148742, 21, 21, 21, 21, 21, 21, 21, 4546164753397694470, 4447542520203657222, 4465433387462820446, 4096279924857761798, 4609794970648513418, 13, 13, 3862505714349223942, 3943657945038807222, 21, 21, 895, 4609457042881419842, 21, 21, 895, 4609883254246218050, 4258418542753288198, 0, 3915916685541412870, 4609298455069559210, 3645806681230610438, 571, 3763145669954867206, 3916232611155169286, 3556041994259787782, 571, 4248681998533906438, 4608521402523496534, 4014583173336518662, 571, 4014942929456164870, 4275958039413084166, 3825844839022833670, 571, 3727099632090468358, 4389105677690932058, 9, 571, 3592325350014111750, 4218509461182630382, 3290707736223756294, 571, 895, 4609413259406412350, 9, 571, 895, 571, 571, 571, 21, 21, 9, 4607567918563177794, 21, 0, 895, 895, 21, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 4546033733693214726, 0, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix2338
  | decide +kernel

theorem ok_root_8_7_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.l suffix2339 = some suffix2340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.l ([4608028129592462002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2340
  | decide +kernel

theorem ok_root_8_7_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.r suffix2340 = some suffix2341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.r ([4003706694450166730] ++ tail) = some tail from by
      intro tail
      rfl) suffix2341
  | decide +kernel

theorem ok_root_8_7_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.l suffix2341 = some suffix2373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.l ([0, 4526125220631249994, 367, 4409032037599679446, 367, 367, 367, 367, 367, 21, 21, 17, 367, 367, 367, 367, 4273923860164306402, 3805549473625311466, 4066758826084504970, 3634413125088168074, 367, 367, 367, 367, 4201866197775689266, 3850585409995868282, 4066758586245285370, 3733492128368666674, 4607374405820367870, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2373
  | decide +kernel

theorem ok_root_8_7_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.r suffix2373 = some suffix2400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 3449765112012991338, 17, 367, 17, 367, 367, 367, 367, 17, 17, 17, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2400
  | decide +kernel

theorem ok_root_8_7_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.l suffix2400 = some suffix2431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.l ([0, 21, 367, 367, 367, 21, 367, 367, 367, 21, 367, 367, 21, 367, 367, 21, 4608405771435923042, 367, 367, 13, 13, 367, 367, 21, 21, 21, 367, 21, 21, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2431
  | decide +kernel

theorem ok_root_8_7_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.r suffix2431 = some suffix2432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.r ([4607803341706983810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2432
  | decide +kernel

theorem ok_root_8_7_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.l suffix2432 = some suffix2465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2465
  | decide +kernel

theorem ok_root_8_7_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.r suffix2465 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_8_7_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.l suffix2498 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

theorem ok_root_8_7_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.r suffix2499 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.r ([3886613550722972282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_8_7_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.l suffix2500 = some suffix2501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.l ([4210872929122223906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2501
  | decide +kernel

theorem ok_root_8_7_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.r suffix2501 = some suffix2502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.r ([3715477056429468146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2502
  | decide +kernel

theorem ok_root_8_7_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.l suffix2502 = some suffix2503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.l ([4607865742503552282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2503
  | decide +kernel

theorem ok_root_8_7_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.r suffix2503 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.r ([4562152773990947138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_8_7_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.l suffix2504 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.l ([4607690301050897426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_8_7_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.r suffix2505 = some suffix2506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.r ([4282930077447350346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2506
  | decide +kernel

theorem ok_root_8_7_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.l suffix2506 = some suffix2537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.l ([0, 21, 3823563156199013582, 4138815558371780754, 3580369273732635654, 4607971064097695458, 4139324264920652690, 1559, 1559, 21, 21, 3751506068255091314, 21, 21, 1559, 4192858342656137626, 4012714262828522606, 3143897861503065886, 3589376674054499334, 2963376395163992030, 4607865094771407498, 3171666139939872182, 1559, 4225872285528604670, 21, 3886614176815655354, 3431750653491076230, 21, 3778940112847510646, 4608780018562788566, 1559] ++ tail) = some tail from by
      intro tail
      rfl) suffix2537
  | decide +kernel

theorem ok_root_8_7_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.r suffix2537 = some suffix2538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.r ([3562477059055976446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2538
  | decide +kernel

theorem ok_root_8_7_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.l suffix2538 = some suffix2571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.l ([0, 3832571431181871186, 3332671813054958498, 3207090309434480714, 3035434837908671370, 1559, 367, 4113023736795364398, 367, 3967679223008798634, 3589376828958616098, 3742499738988840866, 3404729630091930114, 4580168330285253962, 1559, 4300945800851158282, 367, 3053475607181913158, 2540038742019911630, 9, 2063176390695530110, 4311674065953070754, 1559, 3645177132539923742, 3671763130459357182, 3589377137387342274, 3188556719552031838, 9, 2891319667247180942, 1559, 1559, 571, 3053449090766326838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2571
  | decide +kernel

theorem ok_root_8_7_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.r suffix2571 = some suffix2604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.r ([0, 2954369436243254854, 1, 2711175527977643510, 2458982676716830718, 367, 367, 367, 367, 3296642853514484782, 17, 3143520783433124842, 17, 367, 367, 367, 367, 1, 1, 1883084916666978302, 1, 3464570971499573246, 1, 3207786949635112958, 1, 2873304737456529030, 1, 2630110777764433526, 1, 2972383646260125518, 2549511272613814230, 2639117831275183910, 2342231782315180030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2604
  | decide +kernel

theorem ok_root_8_7_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.l suffix2604 = some suffix2637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.l ([0, 4608941903337423970, 4104310304702593274, 1559, 367, 13, 13, 4276440532888445334, 367, 21, 21, 4608182384689275894, 1559, 21, 4302600569573021378, 4608951145604407814, 367, 4023869518325581594, 13, 4487867820228320630, 1559, 13, 13, 4037938866615573362, 3155237740104222834, 21, 3878722004844550922, 1559, 1559, 4321133482103596242, 3771501165905615090, 4609597218345249522, 4140523639286577186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2637
  | decide +kernel

theorem ok_root_8_7_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.r suffix2637 = some suffix2638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.r ([3914723687583981110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2638
  | decide +kernel

theorem ok_root_8_7_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.l suffix2638 = some suffix2671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 1559, 367, 367, 367, 367, 367, 367, 367, 1559, 1559, 571, 367, 571, 367, 571, 367, 571, 1559, 571, 367, 571, 367, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2671
  | decide +kernel

theorem ok_root_8_7_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.r suffix2671 = some suffix2704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2704
  | decide +kernel

theorem ok_root_8_7_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.l suffix2704 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.l ([4400023693075827050] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_7_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.r suffix2705 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.r ([3778527194008542374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_8_7_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.l suffix2706 = some suffix2707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.l ([4048743531062298962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2707
  | decide +kernel

theorem ok_root_8_7_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.r suffix2707 = some suffix2708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.r ([3472282865303170126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2708
  | decide +kernel

theorem ok_root_8_7_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.l suffix2708 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 895, 21, 21, 21, 21, 4508109904854481354, 21, 21, 895, 4608014847664658378, 895, 21, 895, 21, 895, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_8_7_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.r suffix2735 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.r ([4328167749005089846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_8_7_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.l suffix2736 = some suffix2769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.l ([0, 21, 367, 571, 367, 4608318852712202774, 367, 367, 367, 895, 21, 21, 4210873221464786594, 895, 21, 571, 367, 895, 1559, 571, 571, 571, 571, 571, 367, 895, 21, 571, 571, 895, 895, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix2769
  | decide +kernel

theorem ok_root_8_7_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.r suffix2769 = some suffix2802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 21, 367, 367, 367, 367, 367, 367, 367, 1559, 367, 367, 367, 367, 367, 367, 367, 3769520338426731258, 3458772067426508070, 3580369475654920882, 367, 4174843824478288522, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2802
  | decide +kernel

theorem ok_root_8_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_4.r suffix2338 = some suffix2802 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.l T4_7.l T5_4.r suffix2339 = some suffix2802
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_8_7_4_b25_b0
            · exact ok_root_8_7_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
            · exact ok_root_8_7_4_b25_b2
            · exact ok_root_8_7_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
            · exact ok_root_8_7_4_b25_b4
            · exact ok_root_8_7_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2465)
            · exact ok_root_8_7_4_b25_b6
            · exact ok_root_8_7_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
            · exact ok_root_8_7_4_b25_b8
            · exact ok_root_8_7_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_8_7_4_b25_b10
            · exact ok_root_8_7_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
            · exact ok_root_8_7_4_b25_b12
            · exact ok_root_8_7_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_8_7_4_b25_b14
            · exact ok_root_8_7_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_8_7_4_b25_b16
            · exact ok_root_8_7_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2571)
            · exact ok_root_8_7_4_b25_b18
            · exact ok_root_8_7_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
            · exact ok_root_8_7_4_b25_b20
            · exact ok_root_8_7_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
            · exact ok_root_8_7_4_b25_b22
            · exact ok_root_8_7_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_7_4_b25_b24
            · exact ok_root_8_7_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_8_7_4_b25_b26
            · exact ok_root_8_7_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
            · exact ok_root_8_7_4_b25_b28
            · exact ok_root_8_7_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
            · exact ok_root_8_7_4_b25_b30
            · exact ok_root_8_7_4_b25_b31

theorem ok_root_8_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_4.l suffix2802 = some suffix2818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_4.l ([0, 4013831699023475622, 3942956175464443910, 4158733133358821446, 3537412898752033238, 4607445232386790214, 4608319555427356710, 4149172793210040566, 9, 9, 3371051978988712798, 2632585386454111586, 9, 9, 4329369262645834190, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2818
  | decide +kernel

theorem ok_root_8_7_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.l suffix2819 = some suffix2820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.l ([4228887802524907114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2820
  | decide +kernel

theorem ok_root_8_7_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.r suffix2820 = some suffix2821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.r ([3499304565225171530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2821
  | decide +kernel

theorem ok_root_8_7_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.l suffix2821 = some suffix2822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.l ([3198654160441988834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2822
  | decide +kernel

theorem ok_root_8_7_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.r suffix2822 = some suffix2823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.r ([3251730249594149282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2823
  | decide +kernel

theorem ok_root_8_7_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.l suffix2823 = some suffix2856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2856
  | decide +kernel

theorem ok_root_8_7_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.r suffix2856 = some suffix2889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2889
  | decide +kernel

theorem ok_root_8_7_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.l suffix2889 = some suffix2890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.l ([3581903717605045022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2890
  | decide +kernel

theorem ok_root_8_7_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.r suffix2890 = some suffix2923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.r ([0, 367, 367, 3441831231602209654, 3544816249483220194, 367, 367, 367, 367, 367, 367, 4057892510087525222, 17, 367, 367, 367, 367, 367, 367, 2568673786303362682, 2487213460882184234, 367, 367, 367, 367, 367, 367, 3081358861286110826, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2923
  | decide +kernel

theorem ok_root_8_7_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.l suffix2923 = some suffix2924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.l ([4057750974774404834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2924
  | decide +kernel

theorem ok_root_8_7_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.r suffix2924 = some suffix2925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.r ([3571362168414636434] ++ tail) = some tail from by
      intro tail
      rfl) suffix2925
  | decide +kernel

theorem ok_root_8_7_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.l suffix2925 = some suffix2925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2925
  | decide +kernel

theorem ok_root_8_7_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.r suffix2925 = some suffix2926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2926
  | decide +kernel

theorem ok_root_8_7_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.l suffix2926 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.l ([4607523767092097822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_8_7_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.r suffix2927 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_8_7_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.l suffix2957 = some suffix2958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.l ([4607383779944690198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2958
  | decide +kernel

theorem ok_root_8_7_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.r suffix2958 = some suffix2959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.r ([3886614257808910066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2959
  | decide +kernel

theorem ok_root_8_7_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.l suffix2959 = some suffix2960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.l ([2748377704753568330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2960
  | decide +kernel

theorem ok_root_8_7_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.r suffix2960 = some suffix2961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.r ([3013244807748902910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2961
  | decide +kernel

theorem ok_root_8_7_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.l suffix2961 = some suffix2962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.l ([2271585491074783634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2962
  | decide +kernel

theorem ok_root_8_7_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.r suffix2962 = some suffix2963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.r ([2036853317756005462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2963
  | decide +kernel

theorem ok_root_8_7_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.l suffix2963 = some suffix2996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.l ([0, 367, 367, 571, 367, 367, 367, 367, 367, 367, 367, 571, 367, 367, 367, 367, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2996
  | decide +kernel

theorem ok_root_8_7_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.r suffix2996 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_8_7_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.l suffix3029 = some suffix3059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.l ([0, 9, 2118779827517863762, 9, 2010834148179482490, 571, 367, 2200433551021552850, 2029164935455151610, 571, 367, 9, 571, 367, 9, 571, 571, 571, 9, 571, 571, 9, 571, 571, 571, 571, 571, 367, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix3059
  | decide +kernel

theorem ok_root_8_7_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.r suffix3059 = some suffix3092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.r ([0, 367, 367, 1857509631097796810, 1668094821655308962, 367, 367, 367, 367, 367, 367, 2298282161678162098, 367, 367, 367, 367, 367, 1132623708216478642, 367, 1245345528627071666, 979457460679699598, 367, 367, 1061040781079542314, 367, 367, 367, 1659193158336932482, 1451728826142346374, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix3092
  | decide +kernel

theorem ok_root_8_7_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.l suffix3092 = some suffix3093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.l ([3715477866028018082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3093
  | decide +kernel

theorem ok_root_8_7_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.r suffix3093 = some suffix3094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.r ([3179549365385317462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3094
  | decide +kernel

theorem ok_root_8_7_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.l suffix3094 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_8_7_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.r suffix3095 = some suffix3096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.r ([2882312372933364902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3096
  | decide +kernel

theorem ok_root_8_7_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.l suffix3096 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.l ([0, 571, 367, 571, 367, 367, 367, 367, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 571, 571, 571, 571, 367, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_8_7_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.r suffix3129 = some suffix3162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix3162
  | decide +kernel

theorem ok_root_8_7_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.l suffix3162 = some suffix3163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.l ([3108744964334810866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3163
  | decide +kernel

theorem ok_root_8_7_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.r suffix3163 = some suffix3195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.r ([0, 367, 367, 2774999960753514666, 367, 367, 367, 367, 367, 367, 367, 17, 367, 367, 367, 367, 367, 367, 571, 1955433047216483478, 367, 367, 367, 367, 571, 367, 571, 2486382814575102978, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix3195
  | decide +kernel

theorem ok_root_8_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_4.r suffix2818 = some suffix3195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.l T4_7.r T5_4.r suffix2819 = some suffix3195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2959)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2923)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_8_7_4_b27_b0
            · exact ok_root_8_7_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2822)
            · exact ok_root_8_7_4_b27_b2
            · exact ok_root_8_7_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_8_7_4_b27_b4
            · exact ok_root_8_7_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_8_7_4_b27_b6
            · exact ok_root_8_7_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2924)
            · exact ok_root_8_7_4_b27_b8
            · exact ok_root_8_7_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
            · exact ok_root_8_7_4_b27_b10
            · exact ok_root_8_7_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
            · exact ok_root_8_7_4_b27_b12
            · exact ok_root_8_7_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_8_7_4_b27_b14
            · exact ok_root_8_7_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2960)
            · exact ok_root_8_7_4_b27_b16
            · exact ok_root_8_7_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_8_7_4_b27_b18
            · exact ok_root_8_7_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_8_7_4_b27_b20
            · exact ok_root_8_7_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
            · exact ok_root_8_7_4_b27_b22
            · exact ok_root_8_7_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3093)
            · exact ok_root_8_7_4_b27_b24
            · exact ok_root_8_7_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
            · exact ok_root_8_7_4_b27_b26
            · exact ok_root_8_7_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_8_7_4_b27_b28
            · exact ok_root_8_7_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3163)
            · exact ok_root_8_7_4_b27_b30
            · exact ok_root_8_7_4_b27_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
