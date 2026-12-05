import MUB6Joint.FirstArithmetic.Parts.Slab05_04.Part005

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_10_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_5.r T2_4.r T3_11.r T4_10.r T5_11.l suffix6108 = some suffix6679 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.r T2_4.r T3_11.r T4_10.r T5_11.l suffix6109 = some suffix6679
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix6311)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6253)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6200)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6143)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6110)
            · exact ok_root_11_10_11_b30_b0
            · exact ok_root_11_10_11_b30_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6167)
            · exact ok_root_11_10_11_b30_b2
            · exact ok_root_11_10_11_b30_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6220)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6201)
            · exact ok_root_11_10_11_b30_b4
            · exact ok_root_11_10_11_b30_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6221)
            · exact ok_root_11_10_11_b30_b6
            · exact ok_root_11_10_11_b30_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6307)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6283)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6254)
            · exact ok_root_11_10_11_b30_b8
            · exact ok_root_11_10_11_b30_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6284)
            · exact ok_root_11_10_11_b30_b10
            · exact ok_root_11_10_11_b30_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6309)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6308)
            · exact ok_root_11_10_11_b30_b12
            · exact ok_root_11_10_11_b30_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6310)
            · exact ok_root_11_10_11_b30_b14
            · exact ok_root_11_10_11_b30_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6491)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6433)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6371)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6338)
            · exact ok_root_11_10_11_b30_b16
            · exact ok_root_11_10_11_b30_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6400)
            · exact ok_root_11_10_11_b30_b18
            · exact ok_root_11_10_11_b30_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6457)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6434)
            · exact ok_root_11_10_11_b30_b20
            · exact ok_root_11_10_11_b30_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6458)
            · exact ok_root_11_10_11_b30_b22
            · exact ok_root_11_10_11_b30_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6617)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6557)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6524)
            · exact ok_root_11_10_11_b30_b24
            · exact ok_root_11_10_11_b30_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6584)
            · exact ok_root_11_10_11_b30_b26
            · exact ok_root_11_10_11_b30_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6645)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6618)
            · exact ok_root_11_10_11_b30_b28
            · exact ok_root_11_10_11_b30_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6646)
            · exact ok_root_11_10_11_b30_b30
            · exact ok_root_11_10_11_b30_b31

theorem ok_root_11_10_11_b31_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.l suffix6680 = some suffix6713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.l ([0, 4401346868232057086, 3923564570538406994, 3779573369402290694, 3590140160605418650, 4609092726334173806, 1, 4284455596159136390, 3932774156831028442, 4608315019929350286, 4193534583867700110, 4175591455802257670, 3833106125415248894, 1, 21, 4608477695582376278, 1, 1199, 3590315030307927914, 1199, 3252378370633103202, 4555092270017148426, 3996030173232232346, 1251, 3653581126452115338, 1235, 3905277093780387482, 1235, 3526843166013519538, 4608916366428886258, 4284027839331694234, 4320246494889243866, 3905558740102805170] ++ tail) = some tail from by
      intro tail
      rfl) suffix6713
  | decide +kernel

theorem ok_root_11_10_11_b31_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.r suffix6713 = some suffix6714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.r ([3662311300886689314] ++ tail) = some tail from by
      intro tail
      rfl) suffix6714
  | decide +kernel

theorem ok_root_11_10_11_b31_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.l suffix6714 = some suffix6747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.l ([0, 3306466925126611638, 5, 2918964006611841830, 5, 3797794415544627974, 5, 3387742738391757654, 5, 3652980522713346534, 3517722399233537098, 3242985925638091390, 5, 4103824029389943294, 3842350836034303042, 3680265891288707702, 5, 1211, 5, 2405561921358001698, 5, 1211, 3351677567420594042, 2982462185550116426, 5, 1211, 3215963142504838850, 2783583115551962466, 5, 3761558609641600306, 3581141533753079482, 3315482593637430618, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6747
  | decide +kernel

theorem ok_root_11_10_11_b31_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.r suffix6747 = some suffix6748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.r ([3054167738650982066] ++ tail) = some tail from by
      intro tail
      rfl) suffix6748
  | decide +kernel

theorem ok_root_11_10_11_b31_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.l suffix6748 = some suffix6749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.l ([4042060796878910930] ++ tail) = some tail from by
      intro tail
      rfl) suffix6749
  | decide +kernel

theorem ok_root_11_10_11_b31_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.r suffix6749 = some suffix6750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.r ([3915220663916296034] ++ tail) = some tail from by
      intro tail
      rfl) suffix6750
  | decide +kernel

theorem ok_root_11_10_11_b31_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.l suffix6750 = some suffix6782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.l ([0, 4203522718156452790, 3932928122487305578, 3797943880112927710, 5, 9, 9, 9, 5, 1, 1, 4049961050445968086, 5, 9, 9, 9, 3879324417632761554, 3689777177705838538, 3473745695519798962, 5, 9, 3969299215112206410, 3861398052799510354, 5, 4194348092436247954, 3896749551377184490, 3752758109672568226, 5, 9, 4149276400798398290, 9, 3887900741649561394] ++ tail) = some tail from by
      intro tail
      rfl) suffix6782
  | decide +kernel

theorem ok_root_11_10_11_b31_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.r suffix6782 = some suffix6783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.r ([3352051534010513266] ++ tail) = some tail from by
      intro tail
      rfl) suffix6783
  | decide +kernel

theorem ok_root_11_10_11_b31_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.l suffix6783 = some suffix6804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.l ([0, 4608183361959637302, 21, 4535554262402330798, 4049032840128492494, 1, 21, 4607953907698242558, 4193191115366594098, 4193156858388673570, 3778763536314922594, 4608732172494714010, 4535957074449790466, 4608209010967876658, 4130492709913753138, 4607795912968115346, 4436051501248411186, 4454066844310844522, 3958670241520621178, 4608050981966107770, 4328387442533987858] ++ tail) = some tail from by
      intro tail
      rfl) suffix6804
  | decide +kernel

theorem ok_root_11_10_11_b31_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.r suffix6804 = some suffix6805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.r ([4201864003141416762] ++ tail) = some tail from by
      intro tail
      rfl) suffix6805
  | decide +kernel

theorem ok_root_11_10_11_b31_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.l suffix6805 = some suffix6827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.l ([0, 3958944045559968182, 17, 3526466591778665062, 4382801173229334926, 1, 3932247774111724070, 3580544395994199234, 3449895459642930818, 3125566639316137250, 17, 4085527829402350738, 3797094662531970642, 3616968930930717922, 3499725343483229786, 3787534228640339234, 17, 17, 4364443374795617402, 3977001341984699970, 3868906807506236642, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6827
  | decide +kernel

theorem ok_root_11_10_11_b31_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.r suffix6827 = some suffix6828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.r ([3458770708778121146] ++ tail) = some tail from by
      intro tail
      rfl) suffix6828
  | decide +kernel

theorem ok_root_11_10_11_b31_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.l suffix6828 = some suffix6829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.l ([4446813554065675858] ++ tail) = some tail from by
      intro tail
      rfl) suffix6829
  | decide +kernel

theorem ok_root_11_10_11_b31_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.r suffix6829 = some suffix6829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6829
  | decide +kernel

theorem ok_root_11_10_11_b31_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.l suffix6829 = some suffix6830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.l ([3707836736924022386] ++ tail) = some tail from by
      intro tail
      rfl) suffix6830
  | decide +kernel

theorem ok_root_11_10_11_b31_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.r suffix6830 = some suffix6831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.l T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.r ([3698296824990267330] ++ tail) = some tail from by
      intro tail
      rfl) suffix6831
  | decide +kernel

theorem ok_root_11_10_11_b31_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.l suffix6831 = some suffix6863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.l ([0, 1207, 3072607240482175578, 1219, 2856104879758244426, 3451912362996865570, 3388281426376489514, 1219, 3324870426038893130, 1207, 3526982671064365546, 1235, 3162050922113137042, 1251, 3851782751862503842, 1243, 3599339666710460786, 2226792527970536606, 13, 1866099937544305990, 2379052898118663238, 2749465170855988218, 2569048506777214054, 2793771091443063754, 1207, 2847436055365712866, 1243, 2693834280949111886, 1251, 3172073460083284826, 1219, 3108671221478947754] ++ tail) = some tail from by
      intro tail
      rfl) suffix6863
  | decide +kernel

theorem ok_root_11_10_11_b31_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.r suffix6863 = some suffix6864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.l T5_11.r.r ([3225654860938042130] ++ tail) = some tail from by
      intro tail
      rfl) suffix6864
  | decide +kernel

theorem ok_root_11_10_11_b31_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.l suffix6864 = some suffix6897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.l ([0, 1211, 2558727022188689898, 1775110131852245370, 5, 1211, 3027470578261948914, 1211, 5, 1211, 2846685019970206034, 2216137783297177762, 5, 1211, 3279434980593236274, 1211, 5, 1325083042217147934, 2108445597475273870, 1050126640534781190, 5, 2289438301754219758, 2631298457196698654, 1919800436995390630, 5, 1239, 2423390017222081530, 1513619539311459374, 2162076115282164594, 1219, 2928215164035529650, 1223, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6897
  | decide +kernel

theorem ok_root_11_10_11_b31_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.r suffix6897 = some suffix6898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.l T4_10.r.r T5_11.r.r ([2747842927299394338] ++ tail) = some tail from by
      intro tail
      rfl) suffix6898
  | decide +kernel

theorem ok_root_11_10_11_b31_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.l suffix6898 = some suffix6916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.l ([0, 3771931818814913042, 3771641547468847682, 3608992991927982666, 4024098212871330402, 13, 4447287044497504554, 4032340152922388882, 4365835411864418594, 3941986882849601922, 4285131464417909042, 4212528160845068738, 3037669158099876842, 13, 3483578297708731210, 3460787620449549218, 3397271033109674826, 3744743094964656978] ++ tail) = some tail from by
      intro tail
      rfl) suffix6916
  | decide +kernel

theorem ok_root_11_10_11_b31_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.r suffix6916 = some suffix6917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.l T5_11.r.r ([3442474155150646050] ++ tail) = some tail from by
      intro tail
      rfl) suffix6917
  | decide +kernel

theorem ok_root_11_10_11_b31_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.l suffix6917 = some suffix6950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.l ([0, 3483094847026362890, 3415118589110254106, 3082019857642813842, 5, 3906758495046711890, 3735173057526889058, 3546224638247827946, 5, 3834120952011028690, 3635584190939920706, 3406033096556935298, 5, 4086700659628177682, 3924131054171978114, 3807222671079373010, 3662764255507118402, 2902297286354287686, 3009970261341240258, 2649779168132201574, 5, 3307858746871995378, 13, 3190527661906558006, 5, 3370346191786023930, 3342911195286862730, 2982773239475862370, 3072550485945744154, 3735480808752651162, 3599968200189434714, 3474026057688939346, 3424134567005518626] ++ tail) = some tail from by
      intro tail
      rfl) suffix6950
  | decide +kernel

theorem ok_root_11_10_11_b31_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.r suffix6950 = some suffix6951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.l T3_11.r.r T4_10.r.r T5_11.r.r ([3189894704430840674] ++ tail) = some tail from by
      intro tail
      rfl) suffix6951
  | decide +kernel

theorem ok_root_11_10_11_b31_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.l suffix6951 = some suffix6984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.l ([0, 1227, 3859888755687029098, 1235, 3449964948002699562, 1251, 4265731484884662554, 1235, 3851268884652882146, 1227, 4084770039100520762, 1235, 3634410527393732866, 4608432607165970354, 4535622333347395778, 4607812671369000866, 4085166068941715618, 1255, 3216260633699392506, 1235, 3035641848518409254, 1255, 3518507583595354954, 1235, 3509029793213430698, 1231, 3670473285004270678, 1231, 3269618343656414122, 1255, 3959398551967726434, 1235, 3778920615910570834] ++ tail) = some tail from by
      intro tail
      rfl) suffix6984
  | decide +kernel

theorem ok_root_11_10_11_b31_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.r suffix6984 = some suffix6985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.l T5_11.r.r ([3886619678612372734] ++ tail) = some tail from by
      intro tail
      rfl) suffix6985
  | decide +kernel

theorem ok_root_11_10_11_b31_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.l suffix6985 = some suffix7017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.l ([0, 1235, 3116610979803166970, 2621118976800847922, 2837300116971321554, 1235, 3508872545736587450, 3179999594608064858, 3225022903233804434, 3323662926090090546, 3278626474759665890, 2900324767502170154, 4031123581701191594, 3724781672575531146, 3517599141590988706, 3422943981187627122, 1235, 2720311225186515858, 1990605606104333210, 2450016469321251610, 1235, 3189142767959800618, 1239, 2900798429254908610, 1235, 2945359617204255522, 2413935526944668378, 2675143961760037554, 1235, 3423048748350044898, 3089756584478243474, 3134730746393000586] ++ tail) = some tail from by
      intro tail
      rfl) suffix7017
  | decide +kernel

theorem ok_root_11_10_11_b31_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.r suffix7017 = some suffix7018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.l T4_10.r.r T5_11.r.r ([3143517966046133302] ++ tail) = some tail from by
      intro tail
      rfl) suffix7018
  | decide +kernel

theorem ok_root_11_10_11_b31_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.l suffix7018 = some suffix7040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.l ([0, 4609179712054769690, 4563413090674145538, 4608766450042017802, 4166942890146134226, 4402040783452567618, 21, 4608564633907394434, 4373853669649545322, 3978763150155741954, 3735049801230138082, 4023412118001490786, 3770735550407752482, 4168143032546466490, 4257942345824779010, 3951240174964079338, 4608941659289639642, 4149037919081487058, 4608449215192783634, 4112661822232853226, 4437858036152392250, 4347240316898638522] ++ tail) = some tail from by
      intro tail
      rfl) suffix7040
  | decide +kernel

theorem ok_root_11_10_11_b31_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.r suffix7040 = some suffix7041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.l.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.l T5_11.r.r ([3941771181085523030] ++ tail) = some tail from by
      intro tail
      rfl) suffix7041
  | decide +kernel

theorem ok_root_11_10_11_b31_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.l suffix7041 = some suffix7074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.l.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.l ([0, 4149091815863089130, 3842534552887097514, 3689518289618204618, 3554163727169222786, 9, 4095074617939458258, 9, 3833716589606205602, 4428029437405034354, 4022450084267423834, 3941456234934171498, 3725080816749901890, 9, 21, 9, 3977651676742940738, 3752827048041642802, 3563354781097392882, 3306764475247360666, 3288494844418194066, 4086506750444772066, 3860930868193262306, 3725990477191707258, 3599581704630565514, 4067758325163358866, 3770265552027646602, 3590210064406805026, 3472913962540988994, 4212396854685293082, 4031852424539929186, 3959940455252097514, 3761513628147120674] ++ tail) = some tail from by
      intro tail
      rfl) suffix7074
  | decide +kernel

theorem ok_root_11_10_11_b31_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.r suffix7074 = some suffix7075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_10.r.r.v).add T5_11.r.r.v) T1_5.r.r T2_4.r.r T3_11.r.r T4_10.r.r T5_11.r.r ([3563082393885604934] ++ tail) = some tail from by
      intro tail
      rfl) suffix7075
  | decide +kernel

theorem ok_root_11_10_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_5.r T2_4.r T3_11.r T4_10.r T5_11.r suffix6679 = some suffix7075 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.r T2_4.r T3_11.r T4_10.r T5_11.r suffix6680 = some suffix7075
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix6831)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6783)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6748)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6714)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6713)
            · exact ok_root_11_10_11_b31_b0
            · exact ok_root_11_10_11_b31_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6747)
            · exact ok_root_11_10_11_b31_b2
            · exact ok_root_11_10_11_b31_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6750)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6749)
            · exact ok_root_11_10_11_b31_b4
            · exact ok_root_11_10_11_b31_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6782)
            · exact ok_root_11_10_11_b31_b6
            · exact ok_root_11_10_11_b31_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6828)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6805)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6804)
            · exact ok_root_11_10_11_b31_b8
            · exact ok_root_11_10_11_b31_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6827)
            · exact ok_root_11_10_11_b31_b10
            · exact ok_root_11_10_11_b31_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6829)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6829)
            · exact ok_root_11_10_11_b31_b12
            · exact ok_root_11_10_11_b31_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6830)
            · exact ok_root_11_10_11_b31_b14
            · exact ok_root_11_10_11_b31_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6951)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6898)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6864)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6863)
            · exact ok_root_11_10_11_b31_b16
            · exact ok_root_11_10_11_b31_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6897)
            · exact ok_root_11_10_11_b31_b18
            · exact ok_root_11_10_11_b31_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6917)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6916)
            · exact ok_root_11_10_11_b31_b20
            · exact ok_root_11_10_11_b31_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6950)
            · exact ok_root_11_10_11_b31_b22
            · exact ok_root_11_10_11_b31_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix7018)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6985)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6984)
            · exact ok_root_11_10_11_b31_b24
            · exact ok_root_11_10_11_b31_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7017)
            · exact ok_root_11_10_11_b31_b26
            · exact ok_root_11_10_11_b31_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7041)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7040)
            · exact ok_root_11_10_11_b31_b28
            · exact ok_root_11_10_11_b31_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7074)
            · exact ok_root_11_10_11_b31_b30
            · exact ok_root_11_10_11_b31_b31

theorem ok_root_11_10_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_11.v).add T4_10.v).add T5_11.v) T1_5 T2_4 T3_11 T4_10 T5_11 suffix2382 = some suffix7075 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_4 T3_11 T4_10 T5_11 suffix2383 = some suffix7075
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3472)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3288)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2965)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2740)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2653)
            · exact ok_root_11_10_11_b0
            · exact ok_root_11_10_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2878)
            · exact ok_root_11_10_11_b2
            · exact ok_root_11_10_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3016)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3008)
            · exact ok_root_11_10_11_b4
            · exact ok_root_11_10_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3170)
            · exact ok_root_11_10_11_b6
            · exact ok_root_11_10_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3446)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3410)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3401)
            · exact ok_root_11_10_11_b8
            · exact ok_root_11_10_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3440)
            · exact ok_root_11_10_11_b10
            · exact ok_root_11_10_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3453)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3451)
            · exact ok_root_11_10_11_b12
            · exact ok_root_11_10_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3463)
            · exact ok_root_11_10_11_b14
            · exact ok_root_11_10_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4606)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4051)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3766)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3665)
            · exact ok_root_11_10_11_b16
            · exact ok_root_11_10_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3926)
            · exact ok_root_11_10_11_b18
            · exact ok_root_11_10_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4119)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4096)
            · exact ok_root_11_10_11_b20
            · exact ok_root_11_10_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4378)
            · exact ok_root_11_10_11_b22
            · exact ok_root_11_10_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5900)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5368)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5169)
            · exact ok_root_11_10_11_b24
            · exact ok_root_11_10_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5700)
            · exact ok_root_11_10_11_b26
            · exact ok_root_11_10_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6108)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6027)
            · exact ok_root_11_10_11_b28
            · exact ok_root_11_10_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6679)
            · exact ok_root_11_10_11_b30
            · exact ok_root_11_10_11_b31

theorem ok_root_11_10 : run_root_11 T4_10 suffix2341 = some suffix7075 := by
  have h12 : allH [] run_root_11_10 suffix7075 = some suffix7075 := rfl
  have h11 := prepend (f := run_root_11_10) ok_root_11_10_11 h12
  have h10 := prepend (f := run_root_11_10) ok_root_11_10_10 h11
  have h9 := prepend (f := run_root_11_10) ok_root_11_10_9 h10
  have h8 := prepend (f := run_root_11_10) ok_root_11_10_8 h9
  have h7 := prepend (f := run_root_11_10) ok_root_11_10_7 h8
  have h6 := prepend (f := run_root_11_10) ok_root_11_10_6 h7
  have h5 := prepend (f := run_root_11_10) ok_root_11_10_5 h6
  have h4 := prepend (f := run_root_11_10) ok_root_11_10_4 h5
  have h3 := prepend (f := run_root_11_10) ok_root_11_10_3 h4
  have h2 := prepend (f := run_root_11_10) ok_root_11_10_2 h3
  have h1 := prepend (f := run_root_11_10) ok_root_11_10_1 h2
  have h0 := prepend (f := run_root_11_10) ok_root_11_10_0 h1
  exact h0

noncomputable def run_root_11_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_11.v).add T4_11.v).add v.v) T1_5 T2_4 T3_11 T4_11 v

theorem ok_root_11_11_0 : run_root_11_11 T5_0 suffix7075 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_0 ([0, 5, 5, 2792237783034953230] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_1 : run_root_11_11 T5_1 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_2 : run_root_11_11 T5_2 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_3 : run_root_11_11 T5_3 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_4 : run_root_11_11 T5_4 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_5 : run_root_11_11 T5_5 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_6 : run_root_11_11 T5_6 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_7 : run_root_11_11 T5_7 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_8 : run_root_11_11 T5_8 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_9 : run_root_11_11 T5_9 suffix7079 = some suffix7079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7079
  | decide +kernel

theorem ok_root_11_11_10 : run_root_11_11 T5_10 suffix7079 = some suffix7083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_11 T5_10 ([0, 1255020780870169254, 7884529808799618, 692335564047296946] ++ tail) = some tail from by
      intro tail
      rfl) suffix7083
  | decide +kernel

theorem ok_root_11_11_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.l T4_11.l T5_11.l suffix7084 = some suffix7088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.l T4_11.l T5_11.l ([0, 1533302888896204806, 601163241929830950, 1199772947397357574] ++ tail) = some tail from by
      intro tail
      rfl) suffix7088
  | decide +kernel

theorem ok_root_11_11_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.l T4_11.l T5_11.r suffix7088 = some suffix7092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.l T4_11.l T5_11.r ([0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7092
  | decide +kernel

theorem ok_root_11_11_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.l T4_11.r T5_11.l suffix7092 = some suffix7092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.l T4_11.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7092
  | decide +kernel

theorem ok_root_11_11_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.l T4_11.r T5_11.r suffix7092 = some suffix7092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.l T4_11.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7092
  | decide +kernel

theorem ok_root_11_11_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.r T4_11.l T5_11.l suffix7092 = some suffix7117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.r T4_11.l T5_11.l ([0, 1597118796579377158, 1911851453039767558, 1605254817763029326, 1993822642326155270, 2335462289852854694, 1552065284968099846, 1974804944435278302, 1, 1, 1, 89077498645499910, 1254475174703526614, 970405402384528326, 1089157685766517238, 1867237109908108370, 647167146400412238, 1470568637000578106, 1354047914215919622, 1794643659581288486, 1524075743997325750, 1912872404283650054, 2335391929698611654, 1471009390763823110, 1983750553884160526] ++ tail) = some tail from by
      intro tail
      rfl) suffix7117
  | decide +kernel

theorem ok_root_11_11_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.r T4_11.l T5_11.r suffix7117 = some suffix7142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.r T4_11.l T5_11.r ([0, 5, 5, 5, 2587179637394109270, 5, 5, 5, 1, 1, 2649781792910864574, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2614086825928553342, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7142
  | decide +kernel

theorem ok_root_11_11_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.r T4_11.r T5_11.l suffix7142 = some suffix7146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.l T3_11.r T4_11.r T5_11.l ([0, 1668208343719604822, 5, 1722242683025486438] ++ tail) = some tail from by
      intro tail
      rfl) suffix7146
  | decide +kernel

theorem ok_root_11_11_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.r T4_11.r T5_11.r suffix7146 = some suffix7150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_11.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.l T3_11.r T4_11.r T5_11.r ([0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7150
  | decide +kernel

theorem ok_root_11_11_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.l T4_11.l T5_11.l suffix7150 = some suffix7151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.l T4_11.l T5_11.l ([1532669986080813774] ++ tail) = some tail from by
      intro tail
      rfl) suffix7151
  | decide +kernel

theorem ok_root_11_11_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.l T4_11.l T5_11.r suffix7151 = some suffix7151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.l T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7151
  | decide +kernel

theorem ok_root_11_11_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.l T4_11.r T5_11.l suffix7151 = some suffix7151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.l T4_11.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7151
  | decide +kernel

theorem ok_root_11_11_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.l T4_11.r T5_11.r suffix7151 = some suffix7151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.l T4_11.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7151
  | decide +kernel

theorem ok_root_11_11_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.r T4_11.l T5_11.l suffix7151 = some suffix7156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.r T4_11.l T5_11.l ([0, 2343775127008301062, 9, 2776498754797105158, 2424857275886727278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7156
  | decide +kernel

theorem ok_root_11_11_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.r T4_11.l T5_11.r suffix7156 = some suffix7161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.r T4_11.l T5_11.r ([0, 2667382938433220846, 2956105637383107014, 5, 2649605853744722414] ++ tail) = some tail from by
      intro tail
      rfl) suffix7161
  | decide +kernel

theorem ok_root_11_11_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.r T4_11.r T5_11.l suffix7161 = some suffix7161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_4.r T3_11.r T4_11.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7161
  | decide +kernel

theorem ok_root_11_11_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.r T4_11.r T5_11.r suffix7161 = some suffix7161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_4.r.v).add T3_11.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_4.r T3_11.r T4_11.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7161
  | decide +kernel

theorem ok_root_11_11_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_11.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_11.l T4_11.l T5_11.l suffix7161 = some suffix7164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_4.l.v).add T3_11.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_4.l T3_11.l T4_11.l T5_11.l ([0, 21, 6354063130022938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7164
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_04
