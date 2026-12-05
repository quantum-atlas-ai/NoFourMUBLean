import MUB6Joint.FirstArithmetic.Parts.Slab03_08.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_6_11_b18_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.r suffix3625 = some suffix3626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.l T5_11.l.r ([3111983054072494818] ++ tail) = some tail from by
      intro tail
      rfl) suffix3626
  | decide +kernel

theorem ok_root_9_6_11_b18_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.l suffix3626 = some suffix3659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.l ([0, 3583814176127016366, 3763716268898692278, 3853621135410359686, 3952541997739494598, 3638209215208250894, 3827052536570600702, 3916909024587472334, 4015803498654342406, 3237432828695440734, 3426328926599048326, 3538734199120203078, 3646649066564521118, 3255781478559165878, 3453631999188765902, 3583990097585065350, 3691874178728979678, 3344934280437989078, 3538377958316735966, 3655330810863361622, 3772274867727916446, 5, 5, 5, 5, 3048061742556790358, 3246000224003382662, 3389952684131954166, 3502393141385891158, 3030364003278380742, 3255271305956253158, 3408182586828004934, 3529599457027890590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3659
  | decide +kernel

theorem ok_root_9_6_11_b18_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.r suffix3659 = some suffix3660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_3.r.r T2_8.l.r T3_9.l.r T4_6.r.r T5_11.l.r ([3602154030388591538] ++ tail) = some tail from by
      intro tail
      rfl) suffix3660
  | decide +kernel

theorem ok_root_9_6_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_9.l T4_6.r T5_11.l suffix3158 = some suffix3660 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.r T2_8.l T3_9.l T4_6.r T5_11.l suffix3159 = some suffix3660
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3390)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3288)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3225)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3193)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3192)
            · exact ok_root_9_6_11_b18_b0
            · exact ok_root_9_6_11_b18_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3224)
            · exact ok_root_9_6_11_b18_b2
            · exact ok_root_9_6_11_b18_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3258)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3257)
            · exact ok_root_9_6_11_b18_b4
            · exact ok_root_9_6_11_b18_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3287)
            · exact ok_root_9_6_11_b18_b6
            · exact ok_root_9_6_11_b18_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3356)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3322)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3321)
            · exact ok_root_9_6_11_b18_b8
            · exact ok_root_9_6_11_b18_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3355)
            · exact ok_root_9_6_11_b18_b10
            · exact ok_root_9_6_11_b18_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3388)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3387)
            · exact ok_root_9_6_11_b18_b12
            · exact ok_root_9_6_11_b18_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3389)
            · exact ok_root_9_6_11_b18_b14
            · exact ok_root_9_6_11_b18_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3492)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3472)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3440)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3423)
            · exact ok_root_9_6_11_b18_b16
            · exact ok_root_9_6_11_b18_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3471)
            · exact ok_root_9_6_11_b18_b18
            · exact ok_root_9_6_11_b18_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3490)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3489)
            · exact ok_root_9_6_11_b18_b20
            · exact ok_root_9_6_11_b18_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3491)
            · exact ok_root_9_6_11_b18_b22
            · exact ok_root_9_6_11_b18_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3592)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3558)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3525)
            · exact ok_root_9_6_11_b18_b24
            · exact ok_root_9_6_11_b18_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3591)
            · exact ok_root_9_6_11_b18_b26
            · exact ok_root_9_6_11_b18_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3626)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3625)
            · exact ok_root_9_6_11_b18_b28
            · exact ok_root_9_6_11_b18_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3659)
            · exact ok_root_9_6_11_b18_b30
            · exact ok_root_9_6_11_b18_b31

theorem ok_root_9_6_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.l T4_6.r T5_11.r suffix3660 = some suffix3675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.l T4_6.r T5_11.r ([0, 4610445999546573790, 21, 21, 3818388385464747618, 21, 4107278494060389930, 4151540408110139626, 3934976201215211618, 21, 21, 3237283296430950770, 13, 3390986225757764058, 3656056488646884058] ++ tail) = some tail from by
      intro tail
      rfl) suffix3675
  | decide +kernel

theorem ok_root_9_6_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_11.l suffix3675 = some suffix3676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_11.l ([2522014956237422854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3676
  | decide +kernel

theorem ok_root_9_6_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_11.r suffix3676 = some suffix3676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3676
  | decide +kernel

theorem ok_root_9_6_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_11.l suffix3676 = some suffix3694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_11.l ([0, 3936143524377982650, 4476574792887154066, 4610961342365915610, 21, 3129998735628507210, 3512804279080327050, 4179336507574557402, 4458559255410940434, 5, 5, 5, 5, 2697652875785624346, 3057940468236221066, 3701954664489655614, 3818854577890139190, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3694
  | decide +kernel

theorem ok_root_9_6_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_11.r suffix3694 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_9.r T4_6.r T5_11.r ([3918075125873776970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_9_6_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_11.l suffix3695 = some suffix3706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_11.l ([0, 17, 17, 17, 17, 17, 1391608649353693730, 1905018629118011754, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3706
  | decide +kernel

theorem ok_root_9_6_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_11.r suffix3706 = some suffix3707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.l T4_6.l T5_11.r ([2220270646243731194] ++ tail) = some tail from by
      intro tail
      rfl) suffix3707
  | decide +kernel

theorem ok_root_9_6_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_11.l suffix3707 = some suffix3732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_11.l ([0, 2697651998976510458, 3039749434458794258, 3345624772579806042, 13, 17, 17, 3539772137379777426, 3575501867777026714, 2346212684322958314, 2652193576445135594, 3003140095316880430, 13, 2337364295619226522, 2670630341853526810, 3102650295458614430, 3192519978185313218, 17, 17, 13, 13, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3732
  | decide +kernel

theorem ok_root_9_6_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_11.r suffix3732 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.l T4_6.r T5_11.r ([0, 3620335554263542234, 13, 13, 17, 13, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_9_6_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_11.l suffix3739 = some suffix3740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_11.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3740
  | decide +kernel

theorem ok_root_9_6_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_11.r suffix3740 = some suffix3741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.r T4_6.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3741
  | decide +kernel

theorem ok_root_9_6_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_11.l suffix3741 = some suffix3753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_11.l ([0, 17, 17, 17, 17, 17, 17, 3211062322160999606, 3346064577779203110, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3753
  | decide +kernel

theorem ok_root_9_6_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_11.r suffix3753 = some suffix3754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_9.r T4_6.r T5_11.r ([3229076927306996314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3754
  | decide +kernel

theorem ok_root_9_6_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_9.v).add T4_6.v).add T5_11.v) T1_3 T2_8 T3_9 T4_6 T5_11 suffix2944 = some suffix3754 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_8 T3_9 T4_6 T5_11 suffix2945 = some suffix3754
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2981)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2976)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2973)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2951)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2951)
            · exact ok_root_9_6_11_b0
            · exact ok_root_9_6_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2972)
            · exact ok_root_9_6_11_b2
            · exact ok_root_9_6_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2974)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2974)
            · exact ok_root_9_6_11_b4
            · exact ok_root_9_6_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
            · exact ok_root_9_6_11_b6
            · exact ok_root_9_6_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2979)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2977)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2977)
            · exact ok_root_9_6_11_b8
            · exact ok_root_9_6_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2978)
            · exact ok_root_9_6_11_b10
            · exact ok_root_9_6_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2979)
            · exact ok_root_9_6_11_b12
            · exact ok_root_9_6_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2980)
            · exact ok_root_9_6_11_b14
            · exact ok_root_9_6_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3695)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3675)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3158)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3157)
            · exact ok_root_9_6_11_b16
            · exact ok_root_9_6_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3660)
            · exact ok_root_9_6_11_b18
            · exact ok_root_9_6_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3676)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3676)
            · exact ok_root_9_6_11_b20
            · exact ok_root_9_6_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3694)
            · exact ok_root_9_6_11_b22
            · exact ok_root_9_6_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3739)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3707)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3706)
            · exact ok_root_9_6_11_b24
            · exact ok_root_9_6_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3732)
            · exact ok_root_9_6_11_b26
            · exact ok_root_9_6_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3741)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3740)
            · exact ok_root_9_6_11_b28
            · exact ok_root_9_6_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3753)
            · exact ok_root_9_6_11_b30
            · exact ok_root_9_6_11_b31

theorem ok_root_9_6 : run_root_9 T4_6 suffix1960 = some suffix3754 := by
  have h12 : allH [] run_root_9_6 suffix3754 = some suffix3754 := rfl
  have h11 := prepend (f := run_root_9_6) ok_root_9_6_11 h12
  have h10 := prepend (f := run_root_9_6) ok_root_9_6_10 h11
  have h9 := prepend (f := run_root_9_6) ok_root_9_6_9 h10
  have h8 := prepend (f := run_root_9_6) ok_root_9_6_8 h9
  have h7 := prepend (f := run_root_9_6) ok_root_9_6_7 h8
  have h6 := prepend (f := run_root_9_6) ok_root_9_6_6 h7
  have h5 := prepend (f := run_root_9_6) ok_root_9_6_5 h6
  have h4 := prepend (f := run_root_9_6) ok_root_9_6_4 h5
  have h3 := prepend (f := run_root_9_6) ok_root_9_6_3 h4
  have h2 := prepend (f := run_root_9_6) ok_root_9_6_2 h3
  have h1 := prepend (f := run_root_9_6) ok_root_9_6_1 h2
  have h0 := prepend (f := run_root_9_6) ok_root_9_6_0 h1
  exact h0

theorem ok_root_9_7 : run_root_9 T4_7 suffix3754 = some suffix3815 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([0, 0, 3979459840255813994, 9, 3182103113122925910, 0, 9, 4609522888706010278, 9, 4609989287676742742, 9, 9, 1, 4582623732510367646, 4610182158106320726, 1, 3790720273701293598, 4016326865337646742, 4529835078620478806, 3971581139362737526, 9, 0, 4610165497183332386, 21, 4583540006821021642, 21, 4133465208437909930, 9, 4575090710933268386, 0, 21, 21, 21, 21, 4250061047162792946, 21, 4493646852894706726, 21, 4438490952777190734, 21, 4610102787593280926, 21, 3772591526439750838, 3736509953164676042, 3953082957032385806, 3898938606769810446, 4295017878875532614, 21, 4313199403735386802, 4609892178709638222, 21, 4611136559834856494, 4602076292454972290, 4610164900567862342, 21, 3692217226009013210, 3511888523468213074, 4412529282700193030, 4034992174688906254, 3827615486129994658, 4322510067339701302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3815
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix3815 = some suffix3817 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([4609804561393953266, 4339571476267944722] ++ tail) = some tail from by
      intro tail
      rfl) suffix3817
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix3817 = some suffix3817 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3817
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix3817 = some suffix3817 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3817
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix3817 = some suffix3817 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3817
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1955 = some suffix3817 := by
  have h12 : allH [] run_root_9 suffix3817 = some suffix3817 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix3817 = some suffix3831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1666010801494946562, 4287424647802786006, 0, 0, 3138724778370668930, 17, 3157019977404717610, 0, 3417007995665517018, 0, 3927134988822707130, 3846069938263874522, 4609584203877804642, 4078274857209498418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3831
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3831 = some suffix3831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3831
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_3.v).add T2_8.v) T1_3 T2_8 L3 L4 L5 suffix0 = some suffix3831 := by
  have h12 : allH [] run_root suffix3831 = some suffix3831 := rfl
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


end MUB6Joint.Seed0Native.Slab03_08
