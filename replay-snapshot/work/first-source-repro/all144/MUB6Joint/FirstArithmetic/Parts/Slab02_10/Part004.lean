import MUB6Joint.FirstArithmetic.Parts.Slab02_10.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_0_0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_0.r suffix3694 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_0.r ([2957053181739515902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_0_0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_0.l suffix3695 = some suffix3698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_0.l ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3698
  | decide +kernel

theorem ok_root_8_0_0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_0.r suffix3698 = some suffix3699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_0.r ([3217822386624704510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3699
  | decide +kernel

theorem ok_root_8_0_0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_0.l suffix3699 = some suffix3710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_0.l ([0, 1, 1, 1, 1, 1894486686834892150, 2173885501965081974, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3710
  | decide +kernel

theorem ok_root_8_0_0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_0.r suffix3710 = some suffix3711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_0.r ([2984057608148664318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3711
  | decide +kernel

theorem ok_root_8_0_0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add T4_0.v).add T5_0.v) T1_2 T2_10 T3_8 T4_0 T5_0 suffix3246 = some suffix3711 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_10 T3_8 T4_0 T5_0 suffix3247 = some suffix3711
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3371)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3334)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3334)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3272)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3272)
            · exact ok_root_8_0_0_b0
            · exact ok_root_8_0_0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3333)
            · exact ok_root_8_0_0_b2
            · exact ok_root_8_0_0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3334)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3334)
            · exact ok_root_8_0_0_b4
            · exact ok_root_8_0_0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3334)
            · exact ok_root_8_0_0_b6
            · exact ok_root_8_0_0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3371)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3341)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3340)
            · exact ok_root_8_0_0_b8
            · exact ok_root_8_0_0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3370)
            · exact ok_root_8_0_0_b10
            · exact ok_root_8_0_0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3371)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3371)
            · exact ok_root_8_0_0_b12
            · exact ok_root_8_0_0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3371)
            · exact ok_root_8_0_0_b14
            · exact ok_root_8_0_0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3607)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3599)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3460)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3459)
            · exact ok_root_8_0_0_b16
            · exact ok_root_8_0_0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3598)
            · exact ok_root_8_0_0_b18
            · exact ok_root_8_0_0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3600)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3600)
            · exact ok_root_8_0_0_b20
            · exact ok_root_8_0_0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3606)
            · exact ok_root_8_0_0_b22
            · exact ok_root_8_0_0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3695)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3629)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3628)
            · exact ok_root_8_0_0_b24
            · exact ok_root_8_0_0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3694)
            · exact ok_root_8_0_0_b26
            · exact ok_root_8_0_0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3699)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3698)
            · exact ok_root_8_0_0_b28
            · exact ok_root_8_0_0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3710)
            · exact ok_root_8_0_0_b30
            · exact ok_root_8_0_0_b31

theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix3711 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix3712 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix3712 = some suffix3713 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([743102046225828442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3713
  | decide +kernel

theorem ok_root_8_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_11.l suffix3714 = some suffix3715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_11.l ([1450167255268322066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3715
  | decide +kernel

theorem ok_root_8_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_11.r suffix3715 = some suffix3764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_11.r ([0, 1031957508819180790, 2001492478345751702, 1, 2395923158607805074, 2847021524310780842, 1666340568913554614, 0, 9, 1667839588928548086, 9, 1, 1, 1, 1, 2225489990793837394, 9, 1820570867947097390, 2334952424946617534, 1936573725545225318, 2342952505911114782, 1216235640454082446, 1965235085987040934, 1, 1, 1, 1, 1288037402319351174, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3764
  | decide +kernel

theorem ok_root_8_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_11.l suffix3764 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_11.l ([6108009081981714] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_8_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_11.r suffix3765 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_11.r ([0, 6486540228120094, 917321134466215934, 773807827775921678, 21, 592621376156028926, 233252281145892774, 249136052911341566, 0, 934579802853683198, 1615484637668290502, 692431493636800510, 1418051374754570038, 646050051014733822, 1272911733200244734, 457936209759911934, 1053101269566136318, 1, 908810417110024190, 1150656008768364542, 1912937752023048190, 1246242100878515686, 1868138513191410910, 13, 1543462322927403006, 13, 5, 798961452836933630, 1516141272103526398, 800183307789672198, 1552763231108341174, 727255590716518398, 1254915073224007678, 575082645524930558, 1228521907528146678, 800060231915674766, 1624526259671276558, 1345022413909295102, 104791140616626174, 0, 1, 1, 268520945454055422, 827622032484351998, 1, 1, 1, 1, 1, 1, 1, 537435719318597630, 1200501995829379070, 367591315929669630, 1201350347348516526, 1, 1, 367661830258368510, 881639045992554446, 1, 1, 196155299970072574, 791386253214883806, 1, 1, 1, 1, 232430508368207438, 1264141223585652062, 1, 1061505886117174750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_8_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_11.l suffix3836 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_8_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_11.r suffix3836 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_8_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_11.l suffix3836 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_8_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_11.r suffix3836 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_8_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_11.l suffix3836 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_8_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_11.r suffix3836 = some suffix3838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_11.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3838
  | decide +kernel

theorem ok_root_8_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_11.l suffix3838 = some suffix3838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3838
  | decide +kernel

theorem ok_root_8_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_11.r suffix3838 = some suffix3843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_11.r ([0, 1, 32614181154263038, 970369033755934718, 791183728926793502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3843
  | decide +kernel

theorem ok_root_8_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_11.l suffix3843 = some suffix3843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3843
  | decide +kernel

theorem ok_root_8_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_11.r suffix3843 = some suffix3843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3843
  | decide +kernel

theorem ok_root_8_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_11.l suffix3843 = some suffix3843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3843
  | decide +kernel

theorem ok_root_8_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_11.r suffix3843 = some suffix3843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3843
  | decide +kernel

theorem ok_root_8_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_11.l suffix3843 = some suffix3844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_11.l ([2323865106747714306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3844
  | decide +kernel

theorem ok_root_8_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_11.r suffix3844 = some suffix3936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_11.r ([0, 17, 3260613986129480666, 2296844070986672994, 0, 2486039388622306066, 2811410533120297698, 2126147620675382582, 2740074283133529286, 13, 2154870265905466966, 2224786286851742466, 2657632918464306170, 1711376358970084766, 3927749331906064382, 1, 1, 1158023020009451518, 1749097750388740094, 2720182357564938706, 3279217774000171618, 2612122964839082922, 3599778482110848190, 13, 5, 17, 3035433961811753722, 2188757593871395690, 3287636056313483174, 2053649629977734190, 2450344499540184478, 1414147871839522798, 2082021187240857598, 2460305886645403646, 2792239003014433918, 1936555530103409710, 0, 17, 2377908248695479470, 1486195880085900590, 619, 1, 1, 1, 1, 1, 1333073179675749614, 2387235167063154686, 1, 1, 1, 1, 17, 2666138436602313434, 1927548420800088914, 3796541381310217726, 17, 1, 1270023338590416574, 1712263952988762110, 17, 17, 2044641302634884462, 1, 17, 1, 1, 1, 1, 3314656954892454618, 2657131758244989578, 3679448847433932278, 2901293467005280254, 17, 17, 0, 17, 17, 2936354200887233298, 17, 17, 2089880351564623870, 17, 17, 17, 1774425702965989150, 17, 2549045010873003470, 17, 17, 17, 2396555529570533374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3936
  | decide +kernel

theorem ok_root_8_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_11.l suffix3936 = some suffix3937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_11.l ([914696461730455014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3937
  | decide +kernel

theorem ok_root_8_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_11.r suffix3937 = some suffix4139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_11.r ([0, 1568566946247482686, 0, 1515263084652928910, 2390138761649331542, 5, 5, 13, 5, 13, 5, 1014773819153850366, 619, 1371964384363945166, 659, 889235712867278846, 1462098240085417982, 1061330513534393926, 5, 5, 5, 5, 5, 13, 5, 13, 5, 1613435833841360374, 659, 5, 5, 1096172700931612670, 5, 5, 5, 1569938101910903618, 0, 5, 5, 5, 5, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2020236542475247030, 5, 851847775514705918, 0, 681089263513624574, 619, 952892030407679486, 635, 636699689354285054, 1182505421593182206, 655821777905131350, 1318307821514661398, 428561950160850942, 627, 421185713954889590, 1291083484806258142, 1, 1, 313301838596317182, 971398597444640526, 905442688101531646, 627, 1434618783804169262, 1975639570187819866, 807511110466502654, 1407571037092061182, 1124046502725950910, 1651424617643908294, 707072756034858854, 627, 1006460091580292470, 1687233117892385854, 572967512292974590, 1132429067329937406, 700453025625415406, 1354046201946709406, 1173436445268909238, 0, 1327209365291146278, 1741799714916932506, 1498539484805864306, 5, 1124600312972188958, 1525635909058305150, 5, 5, 1052384149240814822, 1525569646726487086, 1300337052167969786, 1642764340585044866, 845289115220975054, 1309414662718102798, 1471627717785951270, 5, 5, 5, 5, 5, 5, 5, 5, 1381032555758754770, 1786672872115149626, 1552459466513849138, 5, 1164930313877462230, 1561510680241118254, 5, 5, 771561276907495422, 1560596427191623550, 1615228686435359958, 2235037762178784170, 0, 5, 5, 5, 5, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1720848856549170758, 0, 1711437213528693958, 2505965089786436402, 5, 5, 1032229426475106302, 1875742959803047382, 5, 5, 17, 2108944421117566166, 1461130097166654434, 2020341152263183074, 752557460124475390, 1406849543693148070, 1123624204885826966, 1669157412784839798, 17, 5, 5, 5, 5, 5, 5, 5, 2577257218303228442, 5, 17, 1883993541332442550, 5, 5, 1704694049694292946, 2092434205014236042, 1433352790394019670, 2046800383270985254, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4139
  | decide +kernel

theorem ok_root_8_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_11.l suffix4139 = some suffix4139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4139
  | decide +kernel

theorem ok_root_8_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_11.r suffix4139 = some suffix4140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_11.r ([2712053742215806974] ++ tail) = some tail from by
      intro tail
      rfl) suffix4140
  | decide +kernel

theorem ok_root_8_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_11.l suffix4140 = some suffix4140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4140
  | decide +kernel

theorem ok_root_8_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_11.r suffix4140 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_11.r ([650633803937213994] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_8_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_11.l suffix4141 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_8_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_11.r suffix4141 = some suffix4148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_11.r ([0, 17, 17, 1981862899842101246, 1, 17, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4148
  | decide +kernel

theorem ok_root_8_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_11.l suffix4148 = some suffix4148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4148
  | decide +kernel

theorem ok_root_8_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_11.r suffix4148 = some suffix4159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_11.r ([0, 689638401364631550, 1469960738100953086, 1443959495850991030, 1, 1254861336949562902, 1262566130465181694, 1937965715332014078, 1849107617704582366, 1659129883827216382, 1678032584686181734] ++ tail) = some tail from by
      intro tail
      rfl) suffix4159
  | decide +kernel

theorem ok_root_8_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_11.l suffix4159 = some suffix4159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4159
  | decide +kernel

theorem ok_root_8_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_11.r suffix4159 = some suffix4160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.r T4_0.l T5_11.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4160
  | decide +kernel

theorem ok_root_8_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_11.l suffix4160 = some suffix4160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4160
  | decide +kernel

theorem ok_root_8_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_11.r suffix4160 = some suffix4161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_8.r T4_0.r T5_11.r ([1686336147988422630] ++ tail) = some tail from by
      intro tail
      rfl) suffix4161
  | decide +kernel

theorem ok_root_8_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add T4_0.v).add T5_11.v) T1_2 T2_10 T3_8 T4_0 T5_11 suffix3713 = some suffix4161 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_10 T3_8 T4_0 T5_11 suffix3714 = some suffix4161
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3843)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3836)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3836)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3764)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3715)
            · exact ok_root_8_0_11_b0
            · exact ok_root_8_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3765)
            · exact ok_root_8_0_11_b2
            · exact ok_root_8_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3836)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3836)
            · exact ok_root_8_0_11_b4
            · exact ok_root_8_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3836)
            · exact ok_root_8_0_11_b6
            · exact ok_root_8_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3843)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3838)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3836)
            · exact ok_root_8_0_11_b8
            · exact ok_root_8_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3838)
            · exact ok_root_8_0_11_b10
            · exact ok_root_8_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3843)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3843)
            · exact ok_root_8_0_11_b12
            · exact ok_root_8_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3843)
            · exact ok_root_8_0_11_b14
            · exact ok_root_8_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4141)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4139)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3936)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3844)
            · exact ok_root_8_0_11_b16
            · exact ok_root_8_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3937)
            · exact ok_root_8_0_11_b18
            · exact ok_root_8_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4140)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4139)
            · exact ok_root_8_0_11_b20
            · exact ok_root_8_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4140)
            · exact ok_root_8_0_11_b22
            · exact ok_root_8_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4159)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4148)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4141)
            · exact ok_root_8_0_11_b24
            · exact ok_root_8_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4148)
            · exact ok_root_8_0_11_b26
            · exact ok_root_8_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4160)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4159)
            · exact ok_root_8_0_11_b28
            · exact ok_root_8_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4160)
            · exact ok_root_8_0_11_b30
            · exact ok_root_8_0_11_b31

theorem ok_root_8_0 : run_root_8 T4_0 suffix3246 = some suffix4161 := by
  have h12 : allH [] run_root_8_0 suffix4161 = some suffix4161 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

theorem ok_root_8_1 : run_root_8 T4_1 suffix4161 = some suffix4201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 0, 1930942171767118634, 1759787570591439850, 17, 1678489440500063542, 0, 5, 2020868874320223066, 5, 5, 5, 5, 5, 5, 5, 5, 2542916994861112334, 1840698784569367146, 2272666159314639810, 571289508596398694, 2533900475686722926, 1804643393096129394, 2164535513074113710, 2542811218490432758, 0, 6353917502261482, 0, 818535910197959586, 21, 0, 1507300822969490090, 5, 1723543552861936490, 5, 5, 5, 5, 0, 1516351410067741774] ++ tail) = some tail from by
      intro tail
      rfl) suffix4201
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix4201 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([287709048663447986] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix4202 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix4202 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix4202 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix4202 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix4202 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix4202 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix4202 = some suffix4203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([1123951396151593162] ++ tail) = some tail from by
      intro tail
      rfl) suffix4203
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix4203 = some suffix4207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([13, 664065438201964274, 274727838910516470, 2368900338425375846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4207
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix4207 = some suffix4215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 3644218805965139966, 3162429600736964606, 2648123713100147586, 0, 3170541611564682582, 3161534138350111942, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4215
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3246 = some suffix4215 := by
  have h12 : allH [] run_root_8 suffix4215 = some suffix4215 := rfl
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

theorem ok_root_9 : run_root T3_9 suffix4215 = some suffix4217 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4217
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4217 = some suffix4217 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4217
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4217 = some suffix4219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2209976222195630078, 2588555950122942374] ++ tail) = some tail from by
      intro tail
      rfl) suffix4219
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_10.v) T1_2 T2_10 L3 L4 L5 suffix0 = some suffix4219 := by
  have h12 : allH [] run_root suffix4219 = some suffix4219 := rfl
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


end MUB6Joint.Seed0Native.Slab02_10
