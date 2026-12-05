import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_09.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_6_2 : run_root_4_6 T5_2 suffix2642 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix2642 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix2642 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix2642 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_5 ([0, 0, 3399023876238544902, 3047145417194258438, 3646676775281967110, 3272447701771255814, 3673383509109510254, 0, 2795704597346259470, 5, 2840332004523446278, 2723361516799143942, 2318358826857795886, 3046302190177096906, 2479428861348025890, 3309237163766214662, 2922306395040763910, 4213559715864515422, 3065379769102112114, 3029561451616845830, 2822581059224293382, 2732645286018928646, 4230862554241052678, 3236253423938572902, 3636167410454632290, 3424374997372280838, 3262817324135432198, 0, 2596847422203437062, 2273001919067328518, 2479024885406594066, 2849109903725568006, 2714195703895572486, 2615204412998918150, 3599936685726023686, 3190698999292784646, 1, 2938207037212254214, 3787755983167603930, 4204489827533103110, 0, 3565818410935558150, 3246274506449428486, 4610724601708908686, 3254732001049042950, 3011740283644215302, 3925461323824136198, 3227851011932561414, 0, 3038330941289398278, 2858371889021911046, 3474644384989552646, 1, 3190680345806684166, 1, 4418242337992204942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_4_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.l T4_6.l T5_6.l suffix2699 = some suffix2715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.l T4_6.l T5_6.l ([0, 3399177284307972302, 3137831582363259830, 3581859799970617578, 3464457753873882090, 3020167585482178566, 2957116787525505142, 3940658237006968378, 3899093038698962950, 3691781822047052462, 4608924928414541482, 4518579380919364074, 4608133955296277226, 3520267697543806982, 4607971699028198302, 4607416686275274586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2715
  | decide +kernel

theorem ok_root_4_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_6.l T5_6.r suffix2715 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_6.l T5_6.r ([0, 3308641601875486154, 3789005037286337506, 3556207640556339654, 4183848931411110746] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_4_6_6_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix2721 = some suffix2722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l ([2597563522552435550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2722
  | decide +kernel

theorem ok_root_4_6_6_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix2722 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r ([2372383206293902562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_4_6_6_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix2723 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l ([2147159888311096562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_4_6_6_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix2724 = some suffix2725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r ([1912990128159069698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2725
  | decide +kernel

theorem ok_root_4_6_6_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix2725 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l ([2740487337363380362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_4_6_6_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r suffix2726 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r ([2569235901775354426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_6_6_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l suffix2727 = some suffix2728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2728
  | decide +kernel

theorem ok_root_4_6_6_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r suffix2728 = some suffix2729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2729
  | decide +kernel

theorem ok_root_4_6_6_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l suffix2729 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l ([2534394973504360454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_4_6_6_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r suffix2730 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r ([0, 9, 1426945017703830254, 1007, 1282926857452261702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_4_6_6_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l suffix2735 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l ([2021129905877553782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_4_6_6_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r suffix2736 = some suffix2737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r ([1696870561000461278] ++ tail) = some tail from by
      intro tail
      rfl) suffix2737
  | decide +kernel

theorem ok_root_4_6_6_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l suffix2737 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l ([2811894883957085930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_4_6_6_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r suffix2738 = some suffix2739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r ([2541432306606807386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2739
  | decide +kernel

theorem ok_root_4_6_6_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l suffix2739 = some suffix2740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l ([2236137621409503114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2740
  | decide +kernel

theorem ok_root_4_6_6_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r suffix2740 = some suffix2741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r ([1965824732217481490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2741
  | decide +kernel

theorem ok_root_4_6_6_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix2741 = some suffix2742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l ([3372577245880922118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2742
  | decide +kernel

theorem ok_root_4_6_6_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix2742 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r ([3291661269203677542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_4_6_6_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix2743 = some suffix2744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l ([2751353975201599686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2744
  | decide +kernel

theorem ok_root_4_6_6_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix2744 = some suffix2777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r ([0, 1769912226837844062, 515, 5, 515, 339, 515, 5, 515, 339, 1679840234257059878, 1364588853121634462, 1301538372414001406, 339, 1472560783316578838, 339, 1183996687878722534, 339, 515, 515, 515, 339, 515, 339, 515, 339, 515, 339, 515, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2777
  | decide +kernel

theorem ok_root_4_6_6_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix2777 = some suffix2778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l ([4222399050764260882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2778
  | decide +kernel

theorem ok_root_4_6_6_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r suffix2778 = some suffix2779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r ([4177150947807467938] ++ tail) = some tail from by
      intro tail
      rfl) suffix2779
  | decide +kernel

theorem ok_root_4_6_6_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l suffix2779 = some suffix2790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2790
  | decide +kernel

theorem ok_root_4_6_6_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r suffix2790 = some suffix2815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r ([0, 339, 5, 339, 3419619245334469070, 339, 5, 339, 5, 5, 339, 515, 339, 515, 339, 515, 515, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2815
  | decide +kernel

theorem ok_root_4_6_6_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l suffix2815 = some suffix2816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l ([4608455330866541102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2816
  | decide +kernel

theorem ok_root_4_6_6_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r suffix2816 = some suffix2845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r ([0, 2444844638559641606, 339, 1007, 339, 1007, 339, 1007, 9, 2111613957412814854, 3648638914825356422, 339, 1007, 339, 2742037653538258950, 339, 1007, 339, 1007, 339, 339, 2678820480770940934, 1007, 339, 1007, 339, 1007, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2845
  | decide +kernel

theorem ok_root_4_6_6_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l suffix2845 = some suffix2878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2878
  | decide +kernel

theorem ok_root_4_6_6_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r suffix2878 = some suffix2911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r ([0, 339, 1007, 339, 1274516826172739694, 339, 1007, 339, 1062513984722178798, 339, 1007, 1400459363248492550, 1265465680770846726, 339, 1007, 339, 1007, 339, 2174839896216797190, 339, 515, 339, 339, 339, 339, 339, 1007, 339, 1805606789158592518, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2911
  | decide +kernel

theorem ok_root_4_6_6_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l suffix2911 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l ([4608689500448018846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_4_6_6_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r suffix2912 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r ([0, 339, 1007, 339, 1007, 339, 4345979983974513078, 339, 339, 1007, 339, 1007, 339, 4607610132980934302, 339, 339, 339, 339, 339, 1007, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_4_6_6_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l suffix2936 = some suffix2964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2964
  | decide +kernel

theorem ok_root_4_6_6_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r suffix2964 = some suffix2997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix2997
  | decide +kernel

theorem ok_root_4_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.l T4_6.r T5_6.l suffix2720 = some suffix2997 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_9.l T3_4.l T4_6.r T5_6.l suffix2721 = some suffix2997
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2722)
            · exact ok_root_4_6_6_b2_b0
            · exact ok_root_4_6_6_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_4_6_6_b2_b2
            · exact ok_root_4_6_6_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_4_6_6_b2_b4
            · exact ok_root_4_6_6_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
            · exact ok_root_4_6_6_b2_b6
            · exact ok_root_4_6_6_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_4_6_6_b2_b8
            · exact ok_root_4_6_6_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
            · exact ok_root_4_6_6_b2_b10
            · exact ok_root_4_6_6_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_4_6_6_b2_b12
            · exact ok_root_4_6_6_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
            · exact ok_root_4_6_6_b2_b14
            · exact ok_root_4_6_6_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_4_6_6_b2_b16
            · exact ok_root_4_6_6_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
            · exact ok_root_4_6_6_b2_b18
            · exact ok_root_4_6_6_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
            · exact ok_root_4_6_6_b2_b20
            · exact ok_root_4_6_6_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_4_6_6_b2_b22
            · exact ok_root_4_6_6_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2816)
            · exact ok_root_4_6_6_b2_b24
            · exact ok_root_4_6_6_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_4_6_6_b2_b26
            · exact ok_root_4_6_6_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_4_6_6_b2_b28
            · exact ok_root_4_6_6_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_4_6_6_b2_b30
            · exact ok_root_4_6_6_b2_b31

theorem ok_root_4_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_6.r T5_6.r suffix2997 = some suffix3142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_6.r T5_6.r ([0, 2174198030809437874, 1696817139970742066, 2406965217067015198, 1912053498313186034, 9, 1381600780242392434, 2270912464495320102, 1695494212209875634, 3048281647319299130, 2786584685308069682, 0, 515, 515, 515, 9, 1256502298797396310, 1400511830752916134, 515, 999480855673967714, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 2039616772717795018, 3699504791543053550, 3172434101262175742, 0, 5, 515, 2951156725832792678, 1453161368617228658, 5, 1165001790580594962, 1748895639950859990, 5, 5, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 515, 2281408561558855094, 0, 1007, 1007, 1007, 1007, 1007, 1007, 0, 9, 1007, 1007, 1007, 1007, 515, 515, 515, 515, 515, 515, 515, 1007, 1007, 1007, 1007, 1007, 1007, 0, 0, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 3432046389223600126, 0, 1007, 1007, 1007, 1007, 1007, 1343888728107523374, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 515, 515, 515, 515, 1007, 1007, 339, 515, 1007, 1007, 339, 1007, 339, 1007, 339, 1007, 0, 1007, 515, 1007, 515, 1007, 1007, 1007, 1007] ++ tail) = some tail from by
      intro tail
      rfl) suffix3142
  | decide +kernel

theorem ok_root_4_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_6.l T5_6.l suffix3142 = some suffix3143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_6.l T5_6.l ([4003706806010579594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3143
  | decide +kernel

theorem ok_root_4_6_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_6.l T5_6.r suffix3143 = some suffix3144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_6.l T5_6.r ([3449763321624767670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3144
  | decide +kernel

theorem ok_root_4_6_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_6.r T5_6.l suffix3144 = some suffix3153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_6.r T5_6.l ([0, 2261747823487753670, 3733930425812082686, 5, 2991686100814143230, 3688455848718593046, 3386714128375164326, 3405064354603736374, 3098493652163559422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3153
  | decide +kernel

theorem ok_root_4_6_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_6.r T5_6.r suffix3153 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_6.r T5_6.r ([0, 3306299095241699326, 2730415251735797758, 2523293211398217726, 3143519284817039062, 3580368351643577618, 2441485689243701246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_4_6_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_6.l T5_6.l suffix3160 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_6.l T5_6.l ([3806305574553714694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_4_6_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_6.l T5_6.r suffix3161 = some suffix3162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_6.l T5_6.r ([3350684637405242954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3162
  | decide +kernel

theorem ok_root_4_6_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_6.r T5_6.l suffix3162 = some suffix3329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_6.r T5_6.l ([0, 2407749023253471238, 2092558622433087494, 1912881195239469062, 1408605606427914446, 2748216118178698474, 2459457976655271786, 2163596989697258962, 1749054717901707226, 1939489333305253894, 2154273130926756986, 1784749263164446282, 4094407905352769542, 0, 9, 3130773851585516546, 1007, 2408631320996503558, 1007, 2876640309144944646, 339, 1007, 2354517902702460934, 2498404461028950022, 1007, 0, 339, 339, 339, 919, 339, 339, 339, 339, 1, 919, 919, 919, 1904079986559729670, 1769068746272530438, 919, 919, 339, 339, 339, 339, 339, 339, 339, 339, 919, 919, 919, 919, 339, 339, 339, 339, 0, 1787425565403586566, 919, 9, 339, 1007, 339, 1007, 9, 919, 919, 1607053500423921670, 1007, 919, 919, 339, 1007, 339, 919, 339, 339, 339, 339, 919, 9, 919, 919, 339, 1007, 339, 919, 3932495110328606726, 3810052143425594630, 0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 0, 339, 1007, 339, 1007, 339, 1007, 339, 339, 1407713532359021462, 1007, 919, 1007, 17, 339, 1451482889950133194, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 2650775709905059846, 2542680411249639430, 2380832600288305158, 0, 919, 919, 919, 919, 919, 2039213633415454726, 919, 919, 919, 3351530929953832966, 3305650517482799526, 2793722705413021806, 2756210981756154798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3329
  | decide +kernel

theorem ok_root_4_6_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_6.r T5_6.r suffix3329 = some suffix3375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_6.r T5_6.r ([0, 1316471496129911362, 0, 1007, 0, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 919, 9, 0, 1007, 1007, 0, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 339, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 1007, 0, 1007, 1007, 0, 919, 1918867691953169770] ++ tail) = some tail from by
      intro tail
      rfl) suffix3375
  | decide +kernel

theorem ok_root_4_6_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_6.l T5_6.l suffix3375 = some suffix3376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_6.l T5_6.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3376
  | decide +kernel

theorem ok_root_4_6_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_6.l T5_6.r suffix3376 = some suffix3376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_6.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3376
  | decide +kernel

theorem ok_root_4_6_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_6.r T5_6.l suffix3376 = some suffix3383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_6.r T5_6.l ([0, 3296642870225578514, 17, 3116543715964979930, 2810254445560269982, 2936355681761724690, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3383
  | decide +kernel

theorem ok_root_4_6_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_6.r T5_6.r suffix3383 = some suffix3388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_6.r T5_6.r ([0, 17, 2549045186296024558, 2368900776150617830, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3388
  | decide +kernel

theorem ok_root_4_6_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.l T4_6.l T5_6.l suffix3388 = some suffix3395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.l T4_6.l T5_6.l ([0, 3844798655695921590, 3529309187092235322, 3852644769841449002, 3646421142835126278, 3835606738618097798, 4428401834703722042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3395
  | decide +kernel

theorem ok_root_4_6_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.l T4_6.l T5_6.r suffix3395 = some suffix3396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.l T4_6.l T5_6.r ([4459320103169238394] ++ tail) = some tail from by
      intro tail
      rfl) suffix3396
  | decide +kernel

theorem ok_root_4_6_6_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix3397 = some suffix3398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l ([3764195932596224006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3398
  | decide +kernel

theorem ok_root_4_6_6_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix3398 = some suffix3399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r ([3529806166821462670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3399
  | decide +kernel

theorem ok_root_4_6_6_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix3399 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_4_6_6_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix3428 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r ([0, 339, 515, 339, 515, 339, 515, 339, 515, 339, 515, 339, 515, 339, 339, 339, 339, 339, 515, 515, 515, 339, 515, 339, 515, 339, 515, 339, 515, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_4_6_6_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix3461 = some suffix3462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l ([4609838931731481778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3462
  | decide +kernel

theorem ok_root_4_6_6_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r suffix3462 = some suffix3475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r ([0, 339, 515, 339, 3600979752467314010, 339, 339, 339, 339, 515, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3475
  | decide +kernel

theorem ok_root_4_6_6_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l suffix3475 = some suffix3489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3489
  | decide +kernel

theorem ok_root_4_6_6_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r suffix3489 = some suffix3521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3521
  | decide +kernel

theorem ok_root_4_6_6_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l suffix3521 = some suffix3522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l ([3344917887677726726] ++ tail) = some tail from by
      intro tail
      rfl) suffix3522
  | decide +kernel

theorem ok_root_4_6_6_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r suffix3522 = some suffix3523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r ([4608572750974354018] ++ tail) = some tail from by
      intro tail
      rfl) suffix3523
  | decide +kernel

theorem ok_root_4_6_6_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l suffix3523 = some suffix3556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3556
  | decide +kernel

theorem ok_root_4_6_6_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r suffix3556 = some suffix3589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3589
  | decide +kernel

theorem ok_root_4_6_6_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l suffix3589 = some suffix3592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l ([0, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3592
  | decide +kernel

theorem ok_root_4_6_6_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r suffix3592 = some suffix3612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3612
  | decide +kernel

theorem ok_root_4_6_6_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l suffix3612 = some suffix3635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3635
  | decide +kernel

theorem ok_root_4_6_6_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r suffix3635 = some suffix3668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r ([0, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339, 339] ++ tail) = some tail from by
      intro tail
      rfl) suffix3668
  | decide +kernel

theorem ok_root_4_6_6_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix3668 = some suffix3669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l ([3754832216239620526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3669
  | decide +kernel

theorem ok_root_4_6_6_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix3669 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r ([3484387540011066366] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_6_6_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix3670 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l ([3665151976621989894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_4_6_6_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix3671 = some suffix3672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r ([3502872529937244702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3672
  | decide +kernel

theorem ok_root_4_6_6_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix3672 = some suffix3672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3672
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_09
