import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_00.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_2.l suffix3816 = some suffix3817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_2.l ([3580368879408520590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3817
  | decide +kernel

theorem ok_root_3_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_2.r suffix3817 = some suffix3818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_2.r ([3526326000827751550] ++ tail) = some tail from by
      intro tail
      rfl) suffix3818
  | decide +kernel

theorem ok_root_3_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_2.l suffix3818 = some suffix3822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_2.l ([0, 5, 5, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3822
  | decide +kernel

theorem ok_root_3_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_2.r suffix3822 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_2.r ([0, 3526325958791666726, 3458772260130487098, 3598576826663836658, 3652426954256710362, 3598383741632232186, 3413850308718107950, 3332671667939400878, 3288268110871665774, 0, 3323664254606900438, 3170542218868522094, 3269858300421741750, 3215578120946236598, 5, 3332671599639190522, 3053606640948354486, 2873304866682682878, 1307, 2837337530964123278, 5, 3116498972102032718, 3562354970257300290, 3449765343991499426, 771, 771, 21, 3616398307234830890, 1307, 3206571178685537274, 1307, 1307, 1307, 3440758067712195402, 5, 3562355043363634198, 21, 3742499001960196386, 21, 4192858788930684722, 21, 3706470376437779026, 4210872621455170322, 0, 21, 3769520874342402178, 771, 167, 21, 21, 1307, 167, 167, 167, 1307, 1307, 167, 167, 167, 167, 21, 167, 167, 167, 167, 1307, 21, 21, 3976686135682201938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_3_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_2.l suffix3891 = some suffix3892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_2.l ([4248633443065667582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3892
  | decide +kernel

theorem ok_root_3_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_2.r suffix3892 = some suffix3898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_2.r ([0, 2108738896149291006, 9, 2585715887458500606, 9, 3314657088747626174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3898
  | decide +kernel

theorem ok_root_3_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_3.r T5_2.l suffix3898 = some suffix3907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_3.r T5_2.l ([0, 2406481182888828550, 2397948371680632286, 2811418404706065814, 2748772218082172182, 2865610481102495422, 2983397902493162894, 3252467505465138590, 3262023799469513902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3907
  | decide +kernel

theorem ok_root_3_3_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix3908 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.l ([0, 1, 1, 1, 1307, 1307, 1, 167, 167, 167, 2090478477844389886, 1307, 167, 1307] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_3_3_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3922 = some suffix3941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.r ([0, 1, 1, 763231341256736766, 9, 1307, 9, 167, 167, 167, 167, 167, 9, 167, 167, 1, 9, 1307, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3941
  | decide +kernel

theorem ok_root_3_3_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3941 = some suffix3964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.l ([0, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 167, 167, 167, 167, 167, 167, 1307, 167, 1307, 1307, 1307, 1307] ++ tail) = some tail from by
      intro tail
      rfl) suffix3964
  | decide +kernel

theorem ok_root_3_3_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3964 = some suffix3997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.r ([0, 167, 7409438304046958, 1307, 7848642054082126, 1307, 1307, 1307, 1307, 1, 7506032294711030, 1307, 7848599188303382, 1307, 9, 1307, 1307, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3997
  | decide +kernel

theorem ok_root_3_3_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3997 = some suffix3998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.l ([4064492135695630334] ++ tail) = some tail from by
      intro tail
      rfl) suffix3998
  | decide +kernel

theorem ok_root_3_3_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3998 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.r ([2171570070785499134] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_3_3_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3999 = some suffix4021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.l ([0, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 167, 1307, 167, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307] ++ tail) = some tail from by
      intro tail
      rfl) suffix4021
  | decide +kernel

theorem ok_root_3_3_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix4021 = some suffix4052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.r ([0, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 167, 167, 167, 167, 1307, 1307, 1307, 167, 1307, 1307, 1307, 167, 1307, 1307, 1307, 1307] ++ tail) = some tail from by
      intro tail
      rfl) suffix4052
  | decide +kernel

theorem ok_root_3_3_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix4052 = some suffix4052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4052
  | decide +kernel

theorem ok_root_3_3_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix4052 = some suffix4053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4053
  | decide +kernel

theorem ok_root_3_3_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix4053 = some suffix4054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.l ([1272673227436638206] ++ tail) = some tail from by
      intro tail
      rfl) suffix4054
  | decide +kernel

theorem ok_root_3_3_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix4054 = some suffix4055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.r ([142912624497307646] ++ tail) = some tail from by
      intro tail
      rfl) suffix4055
  | decide +kernel

theorem ok_root_3_3_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix4055 = some suffix4055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4055
  | decide +kernel

theorem ok_root_3_3_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix4055 = some suffix4055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4055
  | decide +kernel

theorem ok_root_3_3_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix4055 = some suffix4056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.l ([3498401032432525306] ++ tail) = some tail from by
      intro tail
      rfl) suffix4056
  | decide +kernel

theorem ok_root_3_3_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix4056 = some suffix4057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.r ([2908342215502249962] ++ tail) = some tail from by
      intro tail
      rfl) suffix4057
  | decide +kernel

theorem ok_root_3_3_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix4057 = some suffix4076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.l ([0, 167, 167, 167, 167, 2666797990701702942, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4076
  | decide +kernel

theorem ok_root_3_3_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix4076 = some suffix4096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.r ([0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4096
  | decide +kernel

theorem ok_root_3_3_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix4096 = some suffix4123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.l ([0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 1307, 167, 1307, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4123
  | decide +kernel

theorem ok_root_3_3_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix4123 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.r ([0, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_3_3_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix4156 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.l ([0, 1307, 167, 1307, 1307, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_3_3_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix4165 = some suffix4177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.r ([0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4177
  | decide +kernel

theorem ok_root_3_3_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix4177 = some suffix4207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.l ([0, 167, 167, 167, 167, 1307, 167, 1307, 167, 1307, 167, 1307, 167, 1307, 1307, 1307, 167, 167, 167, 167, 1307, 167, 1307, 167, 167, 1307, 167, 167, 1307, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4207
  | decide +kernel

theorem ok_root_3_3_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix4207 = some suffix4240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.r ([0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4240
  | decide +kernel

theorem ok_root_3_3_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix4240 = some suffix4241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.l ([3574253878324060158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4241
  | decide +kernel

theorem ok_root_3_3_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix4241 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_3_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix4242 = some suffix4243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.l ([3611337240284602366] ++ tail) = some tail from by
      intro tail
      rfl) suffix4243
  | decide +kernel

theorem ok_root_3_3_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix4243 = some suffix4244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.r ([2908613764810604282] ++ tail) = some tail from by
      intro tail
      rfl) suffix4244
  | decide +kernel

theorem ok_root_3_3_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix4244 = some suffix4245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.l ([4443062071928082390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4245
  | decide +kernel

theorem ok_root_3_3_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix4245 = some suffix4246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4246
  | decide +kernel

theorem ok_root_3_3_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix4246 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.l ([4610692700084383590] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_3_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix4247 = some suffix4258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.r ([0, 1307, 1307, 167, 1307, 1307, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4258
  | decide +kernel

theorem ok_root_3_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.l T4_3.r T5_2.r suffix3907 = some suffix4258 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.r T3_3.l T4_3.r T5_2.r suffix3908 = some suffix4258
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_3_3_2_b11_b0
            · exact ok_root_3_3_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
            · exact ok_root_3_3_2_b11_b2
            · exact ok_root_3_3_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
            · exact ok_root_3_3_2_b11_b4
            · exact ok_root_3_3_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4021)
            · exact ok_root_3_3_2_b11_b6
            · exact ok_root_3_3_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
            · exact ok_root_3_3_2_b11_b8
            · exact ok_root_3_3_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
            · exact ok_root_3_3_2_b11_b10
            · exact ok_root_3_3_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
            · exact ok_root_3_3_2_b11_b12
            · exact ok_root_3_3_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4056)
            · exact ok_root_3_3_2_b11_b14
            · exact ok_root_3_3_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
            · exact ok_root_3_3_2_b11_b16
            · exact ok_root_3_3_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_3_3_2_b11_b18
            · exact ok_root_3_3_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_3_3_2_b11_b20
            · exact ok_root_3_3_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4207)
            · exact ok_root_3_3_2_b11_b22
            · exact ok_root_3_3_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4241)
            · exact ok_root_3_3_2_b11_b24
            · exact ok_root_3_3_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
            · exact ok_root_3_3_2_b11_b26
            · exact ok_root_3_3_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
            · exact ok_root_3_3_2_b11_b28
            · exact ok_root_3_3_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_3_3_2_b11_b30
            · exact ok_root_3_3_2_b11_b31

theorem ok_root_3_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_2.l suffix4258 = some suffix4259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_2.l ([3553971615001746854] ++ tail) = some tail from by
      intro tail
      rfl) suffix4259
  | decide +kernel

theorem ok_root_3_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_2.r suffix4259 = some suffix4260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_2.r ([4066758320135331622] ++ tail) = some tail from by
      intro tail
      rfl) suffix4260
  | decide +kernel

theorem ok_root_3_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_2.l suffix4260 = some suffix4263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_2.l ([0, 5, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4263
  | decide +kernel

theorem ok_root_3_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_2.r suffix4263 = some suffix4336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_2.r ([0, 3117034851153223070, 3071463241420037910, 0, 1307, 1307, 1307, 1307, 0, 1307, 9, 1307, 1307, 2756369434581933726, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 3296959350291045662, 5, 3484346258162966082, 3733491506972081446, 3607391467650264102, 0, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 0, 1307, 1307, 1307, 167, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 167, 167, 167, 167, 1307, 1307, 1307, 167, 167, 167, 1307, 1307, 21, 4021722290617744026, 4610011999731301422, 0, 1307, 1307, 1307, 1307, 4075765794963889366] ++ tail) = some tail from by
      intro tail
      rfl) suffix4336
  | decide +kernel

theorem ok_root_3_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_2.l suffix4336 = some suffix4338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_2.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4338
  | decide +kernel

theorem ok_root_3_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_2.r suffix4338 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_2.r ([0, 3841577905588996458, 3868600210576988050, 3688455629574949866, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_3_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_2.l suffix4343 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_2.l ([0, 21, 4608660471327163698, 4607363850596195446, 4284682472535386082, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_3_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_2.r suffix4350 = some suffix4559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_2.r ([0, 0, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 21, 4427046170227672218, 21, 4608218375300272142, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 21, 4436053643617969698, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 3690745646319996934, 4607997931716158642, 4068143003724673646, 4537368367840120838, 3708997401541660678, 21, 4167643790770212870] ++ tail) = some tail from by
      intro tail
      rfl) suffix4559
  | decide +kernel

theorem ok_root_3_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_2.l suffix4559 = some suffix4559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4559
  | decide +kernel

theorem ok_root_3_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_2.r suffix4559 = some suffix4559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4559
  | decide +kernel

theorem ok_root_3_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_2.l suffix4559 = some suffix4560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_2.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4560
  | decide +kernel

theorem ok_root_3_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_2.r suffix4560 = some suffix4565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_2.r ([0, 21, 21, 21, 4607664736768025486] ++ tail) = some tail from by
      intro tail
      rfl) suffix4565
  | decide +kernel

theorem ok_root_3_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_2.l suffix4565 = some suffix4566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_2.l ([3932114785554759678] ++ tail) = some tail from by
      intro tail
      rfl) suffix4566
  | decide +kernel

theorem ok_root_3_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_2.r suffix4566 = some suffix4567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_2.r ([3599368334210190702] ++ tail) = some tail from by
      intro tail
      rfl) suffix4567
  | decide +kernel

theorem ok_root_3_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_2.l suffix4567 = some suffix4568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_2.l ([4311528147335814518] ++ tail) = some tail from by
      intro tail
      rfl) suffix4568
  | decide +kernel

theorem ok_root_3_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_2.r suffix4568 = some suffix4679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_2.r ([0, 4609214960853929466, 3812074180068199598, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 4608921181231807326, 4460157751164685162, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 4303581402673745826, 9, 4034103769134861726, 3484673946989817134, 4318959071035473758, 9, 4610033015007198254, 0, 167, 167, 167, 167, 167, 4608085660348753842, 9, 4546665305521369558, 4578049805962672790, 9, 21, 4347998804222185478, 3335893179260990190, 21, 4510444937715642574] ++ tail) = some tail from by
      intro tail
      rfl) suffix4679
  | decide +kernel

theorem ok_root_3_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_2.l suffix4679 = some suffix4680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_2.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4680
  | decide +kernel

theorem ok_root_3_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_2.r suffix4680 = some suffix4681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_2.r ([4553146859905543422] ++ tail) = some tail from by
      intro tail
      rfl) suffix4681
  | decide +kernel

theorem ok_root_3_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_2.l suffix4681 = some suffix4682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_2.l ([4608067820729777198] ++ tail) = some tail from by
      intro tail
      rfl) suffix4682
  | decide +kernel

theorem ok_root_3_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_2.r suffix4682 = some suffix4703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_2.r ([0, 21, 9, 21, 0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 21, 21, 4609598793327225474, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4703
  | decide +kernel

theorem ok_root_3_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_3.v).add T5_2.v) T1_7 T2_0 T3_3 T4_3 T5_2 suffix2916 = some suffix4703 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_3 T4_3 T5_2 suffix2917 = some suffix4703
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
            · exact ok_root_3_3_2_b0
            · exact ok_root_3_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
            · exact ok_root_3_3_2_b2
            · exact ok_root_3_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_3_3_2_b4
            · exact ok_root_3_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_3_3_2_b6
            · exact ok_root_3_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
            · exact ok_root_3_3_2_b8
            · exact ok_root_3_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
            · exact ok_root_3_3_2_b10
            · exact ok_root_3_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
            · exact ok_root_3_3_2_b12
            · exact ok_root_3_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4263)
            · exact ok_root_3_3_2_b14
            · exact ok_root_3_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_3_3_2_b16
            · exact ok_root_3_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_3_3_2_b18
            · exact ok_root_3_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
            · exact ok_root_3_3_2_b20
            · exact ok_root_3_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4560)
            · exact ok_root_3_3_2_b22
            · exact ok_root_3_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4566)
            · exact ok_root_3_3_2_b24
            · exact ok_root_3_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_3_3_2_b26
            · exact ok_root_3_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
            · exact ok_root_3_3_2_b28
            · exact ok_root_3_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
            · exact ok_root_3_3_2_b30
            · exact ok_root_3_3_2_b31

theorem ok_root_3_3_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_3.l suffix4704 = some suffix4705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_3.l ([2703438508452498186] ++ tail) = some tail from by
      intro tail
      rfl) suffix4705
  | decide +kernel

theorem ok_root_3_3_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_3.r suffix4705 = some suffix4705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4705
  | decide +kernel

theorem ok_root_3_3_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.l suffix4706 = some suffix4707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.l ([2361104004071418282] ++ tail) = some tail from by
      intro tail
      rfl) suffix4707
  | decide +kernel

theorem ok_root_3_3_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.r suffix4707 = some suffix4708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.r ([2055685581118330922] ++ tail) = some tail from by
      intro tail
      rfl) suffix4708
  | decide +kernel

theorem ok_root_3_3_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.l suffix4708 = some suffix4741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.l ([0, 163, 163, 163, 163, 163, 355, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix4741
  | decide +kernel

theorem ok_root_3_3_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.r suffix4741 = some suffix4774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.r ([0, 355, 355, 355, 355, 355, 2136697692342253402, 355, 355, 1497740510137456738, 1560869979563579410, 463, 463, 1776541723677317266, 1767719070577449002, 1686724671798826978, 463, 355, 355, 355, 355, 355, 355, 355, 355, 1804002743840945882, 1804064264952477410, 163, 1759239237472523810, 2073823116340401898, 9, 2047074021366420962, 1984111535973807650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4774
  | decide +kernel

theorem ok_root_3_3_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.l suffix4774 = some suffix4775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.l ([3206571666924784242] ++ tail) = some tail from by
      intro tail
      rfl) suffix4775
  | decide +kernel

theorem ok_root_3_3_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.r suffix4775 = some suffix4776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.r ([2568304711173138578] ++ tail) = some tail from by
      intro tail
      rfl) suffix4776
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
