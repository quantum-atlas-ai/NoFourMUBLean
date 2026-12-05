import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.l T4_11.l T5_6.l suffix926 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.l T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_2_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.l T4_11.l T5_6.r suffix926 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.l T4_11.l T5_6.r ([2193143074709152778] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_2_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.l T4_11.r T5_6.l suffix927 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.l T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_2_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.l T4_11.r T5_6.r suffix927 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.l T4_11.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_2_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.r T4_11.l T5_6.l suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.r T4_11.l T5_6.l ([8916732154497434] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_2_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.r T4_11.l T5_6.r suffix928 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.r T4_11.l T5_6.r ([1382601605029520190] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_2_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.r T4_11.r T5_6.l suffix929 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.r T3_2.r T4_11.r T5_6.l ([8661688892287874] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_2_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.r T4_11.r T5_6.r suffix930 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.r T3_2.r T4_11.r T5_6.r ([0, 17, 1490687137285948674, 225176320665545586, 1517436005024687898] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_2_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add T4_11.v).add T5_6.v) T1_2 T2_4 T3_2 T4_11 T5_6 suffix387 = some suffix935 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_4 T3_2 T4_11 T5_6 suffix388 = some suffix935
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix389)
            · exact ok_root_2_11_6_b0
            · exact ok_root_2_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
            · exact ok_root_2_11_6_b2
            · exact ok_root_2_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix392)
            · exact ok_root_2_11_6_b4
            · exact ok_root_2_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix394)
            · exact ok_root_2_11_6_b6
            · exact ok_root_2_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b8
            · exact ok_root_2_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b10
            · exact ok_root_2_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b12
            · exact ok_root_2_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_11_6_b14
            · exact ok_root_2_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_2_11_6_b16
            · exact ok_root_2_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
            · exact ok_root_2_11_6_b18
            · exact ok_root_2_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_2_11_6_b20
            · exact ok_root_2_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
            · exact ok_root_2_11_6_b22
            · exact ok_root_2_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_2_11_6_b24
            · exact ok_root_2_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_2_11_6_b26
            · exact ok_root_2_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
            · exact ok_root_2_11_6_b28
            · exact ok_root_2_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
            · exact ok_root_2_11_6_b30
            · exact ok_root_2_11_6_b31

theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix935 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_7 ([0, 13, 1567248287624316274, 3520754986594828766, 0, 13, 13, 3511461914782073494, 13, 3443696814398448842, 13, 3164860665234375510, 13, 0, 2877232820822266126, 2319349742569517078, 3345071187279638534, 3637299714227929094, 2957876573396029446, 3192264978597015558, 2877022375788253190, 0, 2660848932693590910, 13, 2480546618150380970, 13, 2004079850443895414, 3219110851725643782, 1769584806966814074, 3056972185856020878, 2651744976566453214, 13, 2282854427141460758, 2138545725228410138, 3038852234464870974, 3502714200024555662, 3826406557662175238, 0, 191, 191, 2903563926352176538, 13, 191, 191, 191, 3335839121660011182, 13, 13, 13, 13, 191, 3218921452974260758, 2642570651992409426, 13, 191, 191, 191, 4042332517605188158, 191, 191, 191, 191, 191, 3673424375834845638, 3254607202909619442, 13, 191, 191, 191, 3709365212040897038, 4123582028340428822, 0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 2948974425115504646, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 3574196662994817030, 0, 191, 191, 191, 191, 191, 191, 191, 1295, 191, 191, 707, 3047841841747165862, 191, 2931179259470147678, 707, 2840940141406544382, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 3799288288707043334, 3120004988771475966, 3664602014411530246, 3056739089931060222, 3637457151274369390, 2940274419764056070, 3466373734165647366, 2840852180681523902, 3646526060476923910, 4051603598674595846, 2966865790720917510, 3002981767417930078, 3655533216790388742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix1086 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_2_11_10 : run_root_2_11 T5_10 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix383 = some suffix1087 := by
  have h12 : allH [] run_root_2_11 suffix1087 = some suffix1087 := rfl
  have h11 := prepend (f := run_root_2_11) ok_root_2_11_11 h12
  have h10 := prepend (f := run_root_2_11) ok_root_2_11_10 h11
  have h9 := prepend (f := run_root_2_11) ok_root_2_11_9 h10
  have h8 := prepend (f := run_root_2_11) ok_root_2_11_8 h9
  have h7 := prepend (f := run_root_2_11) ok_root_2_11_7 h8
  have h6 := prepend (f := run_root_2_11) ok_root_2_11_6 h7
  have h5 := prepend (f := run_root_2_11) ok_root_2_11_5 h6
  have h4 := prepend (f := run_root_2_11) ok_root_2_11_4 h5
  have h3 := prepend (f := run_root_2_11) ok_root_2_11_3 h4
  have h2 := prepend (f := run_root_2_11) ok_root_2_11_2 h3
  have h1 := prepend (f := run_root_2_11) ok_root_2_11_1 h2
  have h0 := prepend (f := run_root_2_11) ok_root_2_11_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix32 = some suffix1087 := by
  have h12 : allH [] run_root_2 suffix1087 = some suffix1087 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add v.v) T1_2 T2_4 T3_3 v L5

noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_3.v).add T4_0.v).add v.v) T1_2 T2_4 T3_3 T4_0 v

theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix1087 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix1087 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_3_0_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_6.l suffix1089 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_6.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_3_0_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_6.r suffix1090 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_0.l T5_6.r ([8045807167466518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_3_0_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_6.l suffix1091 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_3_0_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_6.r suffix1091 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.l T4_0.r T5_6.r ([7922524828617838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_3_0_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_6.l suffix1092 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_3_0_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_6.r suffix1092 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_0.l T5_6.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_3_0_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_6.l suffix1093 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_3_0_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_6.r suffix1093 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_3.r T4_0.r T5_6.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_6.l suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_6.r suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_0.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_6.l suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_6.r suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.l T4_0.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_6.l suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_6.r suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_0.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_6.l suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_6.r suffix1094 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_3.r T4_0.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_3_0_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_6.l suffix1094 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_6.l ([7848822878866486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_3_0_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l ([8134137263099110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_3_0_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r suffix1097 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r ([0, 8371288135617662, 8626039851199466, 21, 8538061958909086, 21, 8432912007973866, 21, 371, 21, 8871862614772618, 21, 8783893312408654, 21, 8617278034168730, 21, 21, 707, 707, 8265803973266806, 8520512797846774, 707, 1295, 8160542545956118, 8336223880031398, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_3_0_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l suffix1130 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l ([8054929811377558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_3_0_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r suffix1131 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r ([8283121541426566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_3_0_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l suffix1132 = some suffix1133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1133
  | decide +kernel

theorem ok_root_3_0_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r suffix1133 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r ([8178203141581846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_3_0_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l suffix1134 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_3_0_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r suffix1135 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r ([8081351989423294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_3_0_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l suffix1136 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l ([8309690100231310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_3_0_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r suffix1137 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r ([8819009065798562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_3_0_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l suffix1138 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_3_0_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r suffix1138 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r ([8669415748586742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_3_0_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l suffix1139 = some suffix1140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1140
  | decide +kernel

theorem ok_root_3_0_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r suffix1140 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r ([8388854560508810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_3_0_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l suffix1141 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_3_0_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r suffix1142 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r ([8291994810010702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_3_0_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l suffix1143 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l ([0, 707, 707, 21, 707, 21, 707, 21, 1295, 707, 707, 707, 707, 707, 707, 21, 707, 707, 707, 7725643216109430, 707, 707, 707, 7743355275841166, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_3_0_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r suffix1176 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 383, 383, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 619, 707, 707, 383, 383, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_3_0_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l ([7769443619618622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_3_0_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r suffix1210 = some suffix1243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r ([0, 8019685594316638, 8230354000199518, 124968149262565374, 224130526276419582, 383, 383, 383, 371, 707, 707, 26227109202927614, 107572686489911294, 707, 383, 383, 383, 1295, 1295, 772765559866548222, 383, 383, 383, 383, 383, 707, 707, 791096128413114230, 1299879311892815430, 383, 383, 383, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix1243
  | decide +kernel

theorem ok_root_3_0_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l suffix1243 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l ([7884058044435694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_3_0_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r suffix1244 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r ([0, 707, 707, 383, 383, 1295, 1295, 383, 383, 707, 707, 707, 383, 707, 707, 383, 383, 707, 707, 383, 383, 1295, 383, 383, 383, 707, 707, 383, 383, 707, 707, 383, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_3_0_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l suffix1277 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l ([7752082716708286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel

theorem ok_root_3_0_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r suffix1278 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r ([0, 383, 371, 383, 371, 383, 371, 383, 371, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_3_0_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l suffix1311 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l ([8248332356365614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_3_0_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r suffix1312 = some suffix1345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix1345
  | decide +kernel

theorem ok_root_3_0_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l suffix1345 = some suffix1346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l ([8107569617575574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1346
  | decide +kernel

theorem ok_root_3_0_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r suffix1346 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r ([0, 707, 707, 9, 144066818015952758, 707, 707, 8327033814744750, 8660628638973582, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_3_0_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l suffix1375 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l ([8037663640579198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_3_0_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r suffix1376 = some suffix1409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix1409
  | decide +kernel

theorem ok_root_3_0_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l suffix1409 = some suffix1410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l ([7932059403660622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1410
  | decide +kernel

theorem ok_root_3_0_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r suffix1410 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r ([0, 707, 707, 21, 383, 21, 383, 383, 383, 707, 707, 21, 707, 707, 707, 21, 21, 707, 383, 383, 383, 383, 383, 383, 383, 707, 707, 707, 707, 707, 707, 707, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_3_0_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.l T4_0.l T5_6.r suffix1095 = some suffix1443 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_3.l T4_0.l T5_6.r suffix1096 = some suffix1443
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_3_0_6_b17_b0
            · exact ok_root_3_0_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_3_0_6_b17_b2
            · exact ok_root_3_0_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
            · exact ok_root_3_0_6_b17_b4
            · exact ok_root_3_0_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_3_0_6_b17_b6
            · exact ok_root_3_0_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_3_0_6_b17_b8
            · exact ok_root_3_0_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_3_0_6_b17_b10
            · exact ok_root_3_0_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_3_0_6_b17_b12
            · exact ok_root_3_0_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_3_0_6_b17_b14
            · exact ok_root_3_0_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
            · exact ok_root_3_0_6_b17_b16
            · exact ok_root_3_0_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
            · exact ok_root_3_0_6_b17_b18
            · exact ok_root_3_0_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
            · exact ok_root_3_0_6_b17_b20
            · exact ok_root_3_0_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
            · exact ok_root_3_0_6_b17_b22
            · exact ok_root_3_0_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_3_0_6_b17_b24
            · exact ok_root_3_0_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
            · exact ok_root_3_0_6_b17_b26
            · exact ok_root_3_0_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_3_0_6_b17_b28
            · exact ok_root_3_0_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1410)
            · exact ok_root_3_0_6_b17_b30
            · exact ok_root_3_0_6_b17_b31

theorem ok_root_3_0_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_6.l suffix1443 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_3_0_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_6.r suffix1443 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.l T4_0.r T5_6.r ([0, 8168738357759638, 21, 21, 223695927041515518, 592788331478204414, 21, 0, 383, 371, 371, 383, 371, 371, 383, 383, 383, 383, 371, 383, 383, 383, 383, 383, 371, 383, 383, 383, 383, 383, 383, 383, 187429618322972670, 647424340505140982, 21, 7949076961017470, 34816666378559486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_0_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_6.l suffix1480 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_6.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_0_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_6.r suffix1481 = some suffix1588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_3.r T4_0.l T5_6.r ([0, 21, 21, 21, 21, 21, 0, 21, 8073319071788018, 383, 383, 21, 383, 21, 21, 21, 383, 21, 21, 1295, 1295, 383, 383, 21, 268970213795425186, 383, 383, 21, 1295, 383, 383, 21, 8029578848156594, 21, 383, 21, 0, 383, 383, 371, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 21, 21, 21, 0, 21, 21, 21, 21, 21, 707, 707, 707, 707, 707, 707, 21, 21, 21, 21, 707, 707, 707, 707, 21, 21, 21, 21, 0, 383, 383, 21, 21, 21, 383, 383, 383, 383, 21, 383, 383, 707, 707, 21, 383, 21, 383, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1588
  | decide +kernel

theorem ok_root_3_0_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_6.l suffix1588 = some suffix1588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_3.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1588
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_04
