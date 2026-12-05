import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_00.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_7.l T5_8.l suffix2104 = some suffix2105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_7.l T5_8.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2105
  | decide +kernel

theorem ok_root_9_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_7.l T5_8.r suffix2105 = some suffix2106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_7.l T5_8.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2106
  | decide +kernel

theorem ok_root_9_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_7.r T5_8.l suffix2106 = some suffix2107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_7.r T5_8.l ([3519644818473476102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2107
  | decide +kernel

theorem ok_root_9_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_7.r T5_8.r suffix2107 = some suffix2119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_7.r T5_8.r ([0, 1, 3781019537603657734, 1, 1, 3735667740278542342, 3398495455849705478, 1, 1, 3924836044912738310, 3655173705785335814, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2119
  | decide +kernel

theorem ok_root_9_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_7.l T5_8.l suffix2119 = some suffix2119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2119
  | decide +kernel

theorem ok_root_9_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_7.l T5_8.r suffix2119 = some suffix2119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2119
  | decide +kernel

theorem ok_root_9_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_7.r T5_8.l suffix2119 = some suffix2120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_7.r T5_8.l ([3762979395118276614] ++ tail) = some tail from by
      intro tail
      rfl) suffix2120
  | decide +kernel

theorem ok_root_9_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_7.r T5_8.r suffix2120 = some suffix2123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_7.r T5_8.r ([0, 4114065896369577990, 3898437892295024646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2123
  | decide +kernel

theorem ok_root_9_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_7.v).add T5_8.v) T1_4 T2_0 T3_9 T4_7 T5_8 suffix1668 = some suffix2123 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_9 T4_7 T5_8 suffix1669 = some suffix2123
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
            · exact ok_root_9_7_8_b0
            · exact ok_root_9_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_7_8_b2
            · exact ok_root_9_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
            · exact ok_root_9_7_8_b4
            · exact ok_root_9_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
            · exact ok_root_9_7_8_b6
            · exact ok_root_9_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
            · exact ok_root_9_7_8_b8
            · exact ok_root_9_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
            · exact ok_root_9_7_8_b10
            · exact ok_root_9_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_9_7_8_b12
            · exact ok_root_9_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
            · exact ok_root_9_7_8_b14
            · exact ok_root_9_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_9_7_8_b16
            · exact ok_root_9_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_9_7_8_b18
            · exact ok_root_9_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
            · exact ok_root_9_7_8_b20
            · exact ok_root_9_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2092)
            · exact ok_root_9_7_8_b22
            · exact ok_root_9_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_9_7_8_b24
            · exact ok_root_9_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
            · exact ok_root_9_7_8_b26
            · exact ok_root_9_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_9_7_8_b28
            · exact ok_root_9_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_9_7_8_b30
            · exact ok_root_9_7_8_b31

theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix2123 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_9 ([0, 3655533216790388742, 4051603598674595846, 13, 3002981767417930078, 0, 3646526060476923910, 3038852234464870974, 3799288288707043334, 3056972185856020878, 3637457151274369390, 4123582028340428822, 13, 3466373734165647366, 3574196662994817030, 3219110851725643782, 3664602014411530246, 3826406557662175238, 13, 2840852180681523902, 2138545725228410138, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 1769584806966814074, 3056739089931060222, 13, 0, 511, 511, 511, 511, 13, 13, 1407, 13, 1179, 511, 511, 511, 3673424375834845638, 13, 4105523649633919142, 13, 511, 511, 511, 511, 1179, 13, 1407, 1407, 1179, 511, 511, 511, 1179, 1179, 1179, 1179, 2480546618150380970, 2940274419764056070, 2282854427141460758, 0, 511, 511, 511, 511, 1179, 511, 511, 511, 1179, 2948974425115504646, 1179, 2921821280723972102, 1179, 3165050175730552838, 1179, 3182893419516530694, 511, 511, 511, 511, 1179, 511, 511, 511, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 1179, 2004079850443895414, 3120004988771475966, 2651744976566453214, 3502714200024555662, 2660848932693590910, 1567248287624316274, 0, 13, 13, 3443696814398448842, 13, 3164860665234375510, 3511461914782073494, 13, 13, 2966865790720917510, 0, 3637299714227929094, 2877022375788253190, 2957876573396029446, 2319349742569517078, 3192264978597015558, 3345071187279638534, 2877232820822266126, 3520754986594828766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix2274 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix1666 = some suffix2275 := by
  have h12 : allH [] run_root_9_7 suffix2275 = some suffix2275 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_8.v).add v.v) T1_4 T2_0 T3_9 T4_8 v

theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_5 : run_root_9_8 T5_5 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix2275 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix2275 = some suffix2276 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2276
  | decide +kernel

theorem ok_root_9_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_8.l suffix2277 = some suffix2278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_8.l ([4607576561945108822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2278
  | decide +kernel

theorem ok_root_9_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_8.r suffix2278 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_8.r ([0, 21, 4464406206503223302, 4607813987141984670, 21, 4608529813167669326, 21, 4140578075973681158, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_9_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_8.l suffix2287 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_9_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_8.r suffix2287 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_8.r ([4544139214960961226] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_9_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_8.l suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_9_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_8.r suffix2288 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_8.r ([4608371208506098446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_9_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_8.l suffix2289 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_9_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_8.r suffix2289 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_8.r ([4607320968004839098] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_9_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_8.l suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_9_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_8.r suffix2290 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_8.r ([4329878870777872390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_9_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_8.l suffix2291 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_9_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_8.r suffix2291 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_9_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_8.l suffix2291 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_9_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_8.r suffix2291 = some suffix2292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_8.r ([4609013400220688462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2292
  | decide +kernel

theorem ok_root_9_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_8.l suffix2292 = some suffix2292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2292
  | decide +kernel

theorem ok_root_9_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_8.r suffix2292 = some suffix2292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2292
  | decide +kernel

theorem ok_root_9_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_8.l suffix2292 = some suffix2301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_8.l ([0, 21, 21, 4427045883747296450, 4129808445486212690, 4598182369400677602, 21, 4607524162840748574, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2301
  | decide +kernel

theorem ok_root_9_8_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l suffix2302 = some suffix2303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l ([4607717153387667942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2303
  | decide +kernel

theorem ok_root_9_8_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r suffix2303 = some suffix2336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r ([0, 4608200560597377102, 511, 955, 955, 1239, 1239, 1239, 955, 4410345616214646790, 4167555624645591046, 4608086588858933278, 955, 1239, 1239, 1239, 1239, 511, 511, 955, 511, 1239, 511, 1239, 955, 4545268981512863750, 511, 4607919617601233094, 955, 1239, 1239, 1239, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix2336
  | decide +kernel

theorem ok_root_9_8_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l suffix2336 = some suffix2337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l ([4571161105755571150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2337
  | decide +kernel

theorem ok_root_9_8_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r suffix2337 = some suffix2338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r ([4607480044660065022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2338
  | decide +kernel

theorem ok_root_9_8_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l suffix2338 = some suffix2339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l ([4607839929758655102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2339
  | decide +kernel

theorem ok_root_9_8_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r suffix2339 = some suffix2369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r ([0, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 955, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix2369
  | decide +kernel

theorem ok_root_9_8_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l suffix2369 = some suffix2370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2370
  | decide +kernel

theorem ok_root_9_8_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r suffix2370 = some suffix2371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r ([4607664213637309326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2371
  | decide +kernel

theorem ok_root_9_8_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l suffix2371 = some suffix2372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l ([4554184079329517574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2372
  | decide +kernel

theorem ok_root_9_8_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r suffix2372 = some suffix2373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r ([4194551005644324870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2373
  | decide +kernel

theorem ok_root_9_8_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l suffix2373 = some suffix2374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l ([4607673635923829206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2374
  | decide +kernel

theorem ok_root_9_8_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r suffix2374 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r ([4608086905873150134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_9_8_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l suffix2375 = some suffix2376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2376
  | decide +kernel

theorem ok_root_9_8_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r suffix2376 = some suffix2377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r ([4428711334744088582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2377
  | decide +kernel

theorem ok_root_9_8_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l suffix2377 = some suffix2378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2378
  | decide +kernel

theorem ok_root_9_8_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r suffix2378 = some suffix2379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r ([4608156717151822174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2379
  | decide +kernel

theorem ok_root_9_8_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l suffix2379 = some suffix2412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l ([0, 4607286436928947094, 4607497397115912966, 4427045917931054234, 4562153915283473414, 21, 4607593879613317974, 21, 4607260005809054762, 4607532684315853398, 4607770032756769182, 4607242730863952678, 4607418601067496078, 21, 4607848897340244478, 21, 667, 4400024268803138858, 667, 4174844459006838290, 667, 4517117627538621746, 667, 4282930644240623122, 667, 4607233891955311470, 667, 4363995737552479402, 667, 4607356702660944822, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2412
  | decide +kernel

theorem ok_root_9_8_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r suffix2412 = some suffix2445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r ([0, 511, 511, 1407, 511, 1407, 511, 667, 511, 4608104069459632254, 511, 667, 511, 667, 511, 667, 667, 511, 511, 667, 511, 667, 511, 667, 511, 667, 511, 667, 511, 667, 511, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2445
  | decide +kernel

theorem ok_root_9_8_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l suffix2445 = some suffix2446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l ([4183851735285933618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2446
  | decide +kernel

theorem ok_root_9_8_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r suffix2446 = some suffix2479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 4607207945219572454, 955, 4246902588767323338, 955, 667, 667, 4400024624505840802, 955, 667, 667, 3706470642416027650, 955, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2479
  | decide +kernel

theorem ok_root_9_8_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l suffix2479 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l ([0, 21, 4607690387817636790, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4607215776751191394, 667, 21, 667, 21, 4607567122666628482, 21, 4607215691036096042, 21, 667, 21, 667, 21, 4607830893545382902, 21, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_9_8_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r suffix2509 = some suffix2542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r ([0, 1407, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 667, 667, 1239, 1239, 1239, 1239, 667, 667, 667, 667, 1407, 1407, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2542
  | decide +kernel

theorem ok_root_9_8_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l suffix2542 = some suffix2543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l ([4382009758724924986] ++ tail) = some tail from by
      intro tail
      rfl) suffix2543
  | decide +kernel

theorem ok_root_9_8_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r suffix2543 = some suffix2576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r ([0, 1239, 955, 1239, 955, 1239, 1239, 1239, 955, 667, 667, 1239, 955, 1239, 1239, 1239, 1239, 667, 667, 667, 667, 667, 667, 1239, 667, 667, 667, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2576
  | decide +kernel

theorem ok_root_9_8_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l suffix2576 = some suffix2577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l ([4607911001762521342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2577
  | decide +kernel

theorem ok_root_9_8_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r suffix2577 = some suffix2610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r ([0, 4320326640240513030, 3924590114414817286, 4607990252054999054, 4149269344992849926, 4491419102529511430, 1179, 667, 667, 4023458474736480262, 3708672453148831750, 4239209533583798278, 3870441923407335430, 4176527785330741254, 3897752942848118790, 4401285983420624902, 4077519159430451206, 667, 667, 667, 667, 667, 667, 667, 667, 1179, 1179, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2610
  | decide +kernel

theorem ok_root_9_8_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l suffix2610 = some suffix2611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l ([4607295863132922710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2611
  | decide +kernel

theorem ok_root_9_8_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r suffix2611 = some suffix2638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r ([0, 4607550983842779470, 4508832517158891526, 955, 667, 667, 4607278253809066726, 955, 9, 4607972685613527126, 1239, 9, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2638
  | decide +kernel

theorem ok_root_9_8_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l suffix2638 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l ([4608059951991194054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_9_8_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r suffix2639 = some suffix2672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r ([0, 4608512384039428150, 1239, 667, 667, 21, 1239, 1239, 1239, 4311617898892009478, 4050831058075017222, 4554364081526349830, 1239, 21, 1239, 1239, 1239, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 1179, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2672
  | decide +kernel

theorem ok_root_9_8_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l suffix2672 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l ([4607471188864803758] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_9_8_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r suffix2673 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r ([0, 667, 667, 1239, 667, 1239, 667, 1239, 1239, 1239, 667, 21, 1239, 1239, 1239, 1239, 1239, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_9_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_8.r suffix2301 = some suffix2706 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_9.l T4_8.l T5_8.r suffix2302 = some suffix2706
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2379)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
            · exact ok_root_9_8_8_b17_b0
            · exact ok_root_9_8_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
            · exact ok_root_9_8_8_b17_b2
            · exact ok_root_9_8_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
            · exact ok_root_9_8_8_b17_b4
            · exact ok_root_9_8_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
            · exact ok_root_9_8_8_b17_b6
            · exact ok_root_9_8_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
            · exact ok_root_9_8_8_b17_b8
            · exact ok_root_9_8_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
            · exact ok_root_9_8_8_b17_b10
            · exact ok_root_9_8_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2376)
            · exact ok_root_9_8_8_b17_b12
            · exact ok_root_9_8_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2378)
            · exact ok_root_9_8_8_b17_b14
            · exact ok_root_9_8_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_9_8_8_b17_b16
            · exact ok_root_9_8_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2446)
            · exact ok_root_9_8_8_b17_b18
            · exact ok_root_9_8_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_9_8_8_b17_b20
            · exact ok_root_9_8_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2543)
            · exact ok_root_9_8_8_b17_b22
            · exact ok_root_9_8_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_9_8_8_b17_b24
            · exact ok_root_9_8_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_9_8_8_b17_b26
            · exact ok_root_9_8_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
            · exact ok_root_9_8_8_b17_b28
            · exact ok_root_9_8_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_9_8_8_b17_b30
            · exact ok_root_9_8_8_b17_b31

theorem ok_root_9_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_8.l suffix2706 = some suffix2707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_8.l ([4255909217411442506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2707
  | decide +kernel

theorem ok_root_9_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_8.r suffix2707 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.l T4_8.r T5_8.r ([0, 4183851919139685946, 4363995471239226906, 4607506475687429038, 3886614292704733138, 3706470641942325450, 4030729202152613810, 4003707698600872034, 3679448718326360506, 4066934850763896426, 4400024491411989946, 4526125422192453034, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_9_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_8.l suffix2720 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_8.l ([0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_9_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_8.r suffix2723 = some suffix2826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_8.l T5_8.r ([0, 21, 4608538223212061302, 21, 4607830901846107202, 21, 21, 4608890040857526350, 21, 21, 4607769346781087002, 4608397460271932586, 4598182197760976498, 0, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 4273923187823941626, 1239, 21, 1239, 21, 1239, 667, 667, 1239, 667, 1239, 1239, 1239, 1239, 4608669662774531514, 4607856955791857482, 4608235393334985358, 0, 21, 1239, 1239, 1239, 21, 1239, 21, 4339087217640611846, 21, 1239, 21, 1239, 4608599735876207158, 4609144428192219438, 667, 667, 21, 4609276034923708910, 21, 1239, 4608854783642828942, 4429264462874574854, 21, 667, 21, 4609487149427974182, 21, 1239, 21, 0, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 667, 667, 667, 667, 1239, 1239, 1239, 1239, 667, 667, 667, 667, 21, 1239, 1239, 21, 4609056578830140110, 21, 4608279030416180338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2826
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
