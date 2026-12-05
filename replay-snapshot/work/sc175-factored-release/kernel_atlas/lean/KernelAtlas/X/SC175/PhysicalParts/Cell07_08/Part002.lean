import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_08.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_9_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_1.l suffix2947 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_1.l ([0, 1076169287191762646, 2715669885165605558, 0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 0, 17, 399, 17, 4413043845785456662, 399, 3890872115533062150, 720574504124442278, 399, 2274316188884853310, 399, 399, 4106974898294517766, 17, 399, 17, 399, 399, 17, 399, 399, 17, 399, 399, 4341197357611028646, 5, 0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 3844450641397159210, 651982250027522322, 2156335101019952698, 0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 0, 9006068424488930, 399, 288229446279546698, 531067701456541278, 399, 4070436022813716886, 7646402051451522, 8557767753943202, 399, 8633230660040462, 423336778590775646, 399, 648516956748200114, 399, 399, 4196457595977863854, 399, 8953304013191750, 399, 387044970466384050, 0, 399, 399, 399, 399, 399, 399, 399, 399, 399, 399, 0, 399, 4249546192767161354, 399, 399, 399, 5, 399, 399, 5, 5, 3156494496435279394, 1774257310261058318, 0, 399, 399, 399, 17, 399, 17, 399, 5, 3745291992691644130, 0, 399, 399, 399, 399, 399, 399, 846595823687965442, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_1_9_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_1.r suffix3126 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_1.r ([0, 2517511208712176166, 1832964357778359190, 3610527652701541450, 17, 2454461002948294178, 3556334537053050466] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_1_9_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_9.v).add T5_1.v) T1_7 T2_8 T3_1 T4_9 T5_1 suffix2171 = some suffix3133 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_8 T3_1 T4_9 T5_1 suffix2172 = some suffix3133
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
            · exact ok_root_1_9_1_b0
            · exact ok_root_1_9_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_1_9_1_b2
            · exact ok_root_1_9_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
            · exact ok_root_1_9_1_b4
            · exact ok_root_1_9_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
            · exact ok_root_1_9_1_b6
            · exact ok_root_1_9_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_1_9_1_b8
            · exact ok_root_1_9_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_1_9_1_b10
            · exact ok_root_1_9_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_1_9_1_b12
            · exact ok_root_1_9_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
            · exact ok_root_1_9_1_b14
            · exact ok_root_1_9_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
            · exact ok_root_1_9_1_b16
            · exact ok_root_1_9_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_1_9_1_b18
            · exact ok_root_1_9_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
            · exact ok_root_1_9_1_b20
            · exact ok_root_1_9_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_1_9_1_b22
            · exact ok_root_1_9_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_1_9_1_b24
            · exact ok_root_1_9_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
            · exact ok_root_1_9_1_b26
            · exact ok_root_1_9_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_1_9_1_b28
            · exact ok_root_1_9_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
            · exact ok_root_1_9_1_b30
            · exact ok_root_1_9_1_b31

theorem ok_root_1_9_2 : run_root_1_9 T5_2 suffix3133 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_7 : run_root_1_9 T5_7 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix3134 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix3134 = some suffix3137 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_11 ([0, 2083099553160702266, 3744276931584531026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3137
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix61 = some suffix3137 := by
  have h12 : allH [] run_root_1_9 suffix3137 = some suffix3137 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

noncomputable def run_root_1_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_10.v).add v.v) T1_7 T2_8 T3_1 T4_10 v

theorem ok_root_1_10_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_0.l suffix3138 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_0.l ([0, 1106126296929958146, 13, 1497376514825902530, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 835, 579, 579, 579, 835, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 835, 579, 13, 0, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 579, 835, 835, 835, 781242601586735786, 1087337842557410018, 1207875103999909094, 0, 835, 579, 835, 835, 835, 579, 835, 579, 185496416045235774, 131835850387193182, 835, 835, 644037346830884702, 428145833535643358, 835, 835, 13, 579, 835, 835, 554905934564417046, 579, 835, 579, 312146961089928502, 835, 671111549354512350, 455220010289463158, 707096280009080822, 835, 1495947150334622974, 0, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 13, 0, 579, 579, 579, 579, 579, 579, 579, 13, 13, 0, 579, 13, 13, 399, 13, 579, 399, 13, 399, 626506131999768510, 399, 13, 399, 13, 1731132686840302694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_1_10_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l suffix3271 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l ([845374915161815026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_1_10_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r suffix3272 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r ([809773106192184962] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_1_10_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l suffix3273 = some suffix3274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l ([1165007343234938946] ++ tail) = some tail from by
      intro tail
      rfl) suffix3274
  | decide +kernel

theorem ok_root_1_10_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r suffix3274 = some suffix3275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r ([1097977007913826010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3275
  | decide +kernel

theorem ok_root_1_10_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l suffix3275 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 547, 579, 579, 579, 547, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_1_10_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r suffix3308 = some suffix3341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 547, 547, 547, 547, 547, 547, 547, 547, 579, 579, 579, 579, 579, 579, 579, 579, 315, 315, 315, 315, 579, 579, 547, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3341
  | decide +kernel

theorem ok_root_1_10_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l suffix3341 = some suffix3373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l ([0, 835, 579, 835, 835, 579, 579, 835, 835, 835, 547, 835, 835, 579, 547, 835, 547, 579, 579, 835, 579, 579, 835, 835, 835, 579, 835, 835, 579, 579, 835, 835] ++ tail) = some tail from by
      intro tail
      rfl) suffix3373
  | decide +kernel

theorem ok_root_1_10_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r suffix3373 = some suffix3406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r ([0, 835, 835, 835, 835, 579, 547, 835, 835, 547, 547, 547, 547, 547, 547, 547, 547, 579, 1310394330023720034, 835, 835, 579, 579, 835, 835, 315, 315, 835, 315, 547, 315, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix3406
  | decide +kernel

theorem ok_root_1_10_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l suffix3406 = some suffix3407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l ([448460014097480106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3407
  | decide +kernel

theorem ok_root_1_10_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r suffix3407 = some suffix3408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r ([376930563153459242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3408
  | decide +kernel

theorem ok_root_1_10_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l suffix3408 = some suffix3409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l ([826595256861293058] ++ tail) = some tail from by
      intro tail
      rfl) suffix3409
  | decide +kernel

theorem ok_root_1_10_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r suffix3409 = some suffix3410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r ([683078477502478482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3410
  | decide +kernel

theorem ok_root_1_10_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l suffix3410 = some suffix3443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l ([0, 579, 547, 579, 547, 579, 547, 579, 547, 51210861527678038, 547, 835, 547, 579, 547, 835, 547, 579, 399, 579, 579, 399, 399, 579, 547, 399, 399, 835, 547, 399, 399, 579, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix3443
  | decide +kernel

theorem ok_root_1_10_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r suffix3443 = some suffix3476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r ([0, 547, 547, 547, 315, 547, 547, 547, 547, 547, 547, 547, 315, 547, 547, 547, 547, 315, 315, 315, 315, 399, 315, 315, 315, 315, 315, 315, 315, 399, 315, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3476
  | decide +kernel

theorem ok_root_1_10_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l suffix3476 = some suffix3509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l ([0, 835, 547, 835, 547, 835, 547, 835, 547, 835, 547, 835, 547, 547, 547, 835, 547, 835, 547, 835, 835, 579, 547, 835, 547, 835, 547, 835, 547, 835, 547, 835, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix3509
  | decide +kernel

theorem ok_root_1_10_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r suffix3509 = some suffix3542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r ([0, 547, 315, 547, 547, 547, 547, 547, 547, 547, 315, 547, 547, 547, 547, 547, 547, 315, 315, 315, 315, 315, 315, 547, 315, 315, 315, 315, 315, 315, 315, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3542
  | decide +kernel

theorem ok_root_1_10_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l suffix3542 = some suffix3543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l ([1201220858148362450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3543
  | decide +kernel

theorem ok_root_1_10_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r suffix3543 = some suffix3544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r ([954107818435057586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3544
  | decide +kernel

theorem ok_root_1_10_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l suffix3544 = some suffix3545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3545
  | decide +kernel

theorem ok_root_1_10_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r suffix3545 = some suffix3546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r ([1282800222228797466] ++ tail) = some tail from by
      intro tail
      rfl) suffix3546
  | decide +kernel

theorem ok_root_1_10_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l suffix3546 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 399, 579, 579, 399, 399, 579, 579, 579, 579, 579, 579, 579, 579, 399, 399, 579, 399, 399, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_1_10_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r suffix3576 = some suffix3609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r ([0, 579, 579, 579, 315, 579, 579, 579, 579, 315, 315, 315, 315, 399, 315, 315, 315, 579, 579, 579, 315, 579, 579, 579, 579, 315, 315, 315, 315, 399, 315, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3609
  | decide +kernel

theorem ok_root_1_10_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l suffix3609 = some suffix3626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l ([0, 579, 579, 579, 835, 835, 579, 835, 579, 579, 835, 835, 579, 13, 579, 579, 835] ++ tail) = some tail from by
      intro tail
      rfl) suffix3626
  | decide +kernel

theorem ok_root_1_10_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r suffix3626 = some suffix3652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r ([0, 579, 315, 579, 579, 835, 1995091466035696526, 315, 315, 315, 315, 315, 315, 579, 315, 13, 579, 579, 315, 315, 315, 315, 315, 315, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3652
  | decide +kernel

theorem ok_root_1_10_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l suffix3652 = some suffix3653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l ([880990295967726138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3653
  | decide +kernel

theorem ok_root_1_10_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r suffix3653 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r ([530298862930123066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_1_10_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l suffix3654 = some suffix3655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l ([1182617121632795258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3655
  | decide +kernel

theorem ok_root_1_10_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r suffix3655 = some suffix3656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r ([926501280669292962] ++ tail) = some tail from by
      intro tail
      rfl) suffix3656
  | decide +kernel

theorem ok_root_1_10_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l suffix3656 = some suffix3689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l ([0, 399, 399, 579, 315, 399, 399, 579, 399, 399, 399, 528829916221471798, 315, 399, 399, 399, 399, 399, 399, 13, 315, 399, 399, 399, 399, 399, 399, 399, 315, 399, 399, 399, 399] ++ tail) = some tail from by
      intro tail
      rfl) suffix3689
  | decide +kernel

theorem ok_root_1_10_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r suffix3689 = some suffix3722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r ([0, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3722
  | decide +kernel

theorem ok_root_1_10_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l suffix3722 = some suffix3752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l ([0, 835, 315, 835, 835, 579, 579, 835, 835, 835, 315, 835, 835, 835, 579, 835, 835, 315, 13, 13, 579, 835, 835, 13, 315, 315, 924583733660704278, 315, 835, 835] ++ tail) = some tail from by
      intro tail
      rfl) suffix3752
  | decide +kernel

theorem ok_root_1_10_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r suffix3752 = some suffix3785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r ([0, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3785
  | decide +kernel

theorem ok_root_1_10_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_0.r suffix3270 = some suffix3785 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.l T4_10.l T5_0.r suffix3271 = some suffix3785
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3406)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
            · exact ok_root_1_10_0_b1_b0
            · exact ok_root_1_10_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
            · exact ok_root_1_10_0_b1_b2
            · exact ok_root_1_10_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
            · exact ok_root_1_10_0_b1_b4
            · exact ok_root_1_10_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_1_10_0_b1_b6
            · exact ok_root_1_10_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_1_10_0_b1_b8
            · exact ok_root_1_10_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
            · exact ok_root_1_10_0_b1_b10
            · exact ok_root_1_10_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
            · exact ok_root_1_10_0_b1_b12
            · exact ok_root_1_10_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_1_10_0_b1_b14
            · exact ok_root_1_10_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
            · exact ok_root_1_10_0_b1_b16
            · exact ok_root_1_10_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3545)
            · exact ok_root_1_10_0_b1_b18
            · exact ok_root_1_10_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
            · exact ok_root_1_10_0_b1_b20
            · exact ok_root_1_10_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_1_10_0_b1_b22
            · exact ok_root_1_10_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
            · exact ok_root_1_10_0_b1_b24
            · exact ok_root_1_10_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
            · exact ok_root_1_10_0_b1_b26
            · exact ok_root_1_10_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
            · exact ok_root_1_10_0_b1_b28
            · exact ok_root_1_10_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
            · exact ok_root_1_10_0_b1_b30
            · exact ok_root_1_10_0_b1_b31

theorem ok_root_1_10_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_0.l suffix3785 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_0.l ([0, 1848718858001086770, 1631213468536732750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_1_10_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_0.r suffix3788 = some suffix3927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_0.r ([0, 1444098578610665626, 1372634917824886594, 0, 835, 835, 835, 835, 835, 835, 835, 835, 0, 835, 835, 835, 547, 547, 547, 835, 835, 835, 835, 835, 547, 835, 1159685707283569234, 1007214402081913106, 1281749166774548882, 0, 835, 835, 835, 835, 547, 835, 835, 547, 835, 835, 547, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 547, 835, 0, 547, 547, 835, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 315, 835, 835, 547, 547, 835, 547, 547, 315, 835, 547, 547, 315, 547, 547, 4607573876383673198, 0, 835, 835, 835, 547, 835, 835, 547, 4352689462881983002, 4524468362603079802, 13, 1273155306447936010, 0, 835, 835, 835, 835, 835, 835, 835, 835, 835, 0, 315, 315, 835, 835, 315, 835, 835, 315, 315, 835, 315, 315, 315, 835, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 835, 315, 4572609379818720250] ++ tail) = some tail from by
      intro tail
      rfl) suffix3927
  | decide +kernel

theorem ok_root_1_10_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_10.l T5_0.l suffix3927 = some suffix4160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_10.l T5_0.l ([0, 2469094105937283810, 0, 579, 579, 579, 579, 579, 579, 835, 579, 579, 579, 835, 579, 579, 579, 835, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 4608638322012903166, 579, 2640037377412369202, 0, 835, 579, 835, 835, 835, 835, 835, 835, 835, 835, 579, 579, 835, 579, 835, 835, 579, 835, 4608511281426716022, 0, 4608850137028383454, 579, 579, 4189650531780908058, 579, 4608287255794459794, 579, 3743840844315105346, 3743796906757724258, 579, 579, 4505152764850873622, 579, 4608638884510901738, 579, 579, 3716915986260039834, 0, 835, 835, 835, 835, 2458971353216740694, 0, 1540236926271999518, 579, 835, 579, 2783231857339833518, 579, 835, 579, 1819460549610319326, 1720381246264937934, 835, 835, 9, 2783231865929776286, 2675145406094851286, 835, 579, 579, 835, 579, 3026426383162440998, 579, 3008411941661441318, 579, 1927546940641857094, 579, 1936554088331898430, 835, 2846282329339977006, 579, 2828267905035607334, 2972383161839189222, 2558050519006063894, 0, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 2801246272890756374, 835, 835, 3526669178159242122, 0, 3387049124170832746, 579, 3405010789055077242, 3553911103115237986, 3599360524107651482, 3599334178753092010, 3404957935296584594, 3413903604833065898, 3414378542048221978, 579, 3423341803770747690, 579, 3581508810260355482, 3581486862952307106, 3423253782828424002, 3432208239867992922, 3500158135505525354, 4607794987794773698, 13, 0, 579, 579, 579, 579, 579, 579, 579, 13, 579, 579, 579, 13, 579, 579, 579, 579, 579, 579, 579, 0, 579, 579, 835, 579, 13, 0, 579, 579, 579, 579, 579, 579, 0, 21, 3080687677600194558, 0, 1819459888411717606, 579, 13, 579, 3233776769702042942, 579, 3242652018996682142, 579, 399, 1999604328571596526, 579, 3170541674220870982, 399, 579, 579, 579, 399, 2143719456492507054, 399, 3278883177560546574, 0, 835, 835, 835, 835, 835, 835, 3134512825628859726, 835, 13, 4608924086822755010, 13, 3287758426846797174, 4401389709348333650, 4608432283212286206] ++ tail) = some tail from by
      intro tail
      rfl) suffix4160
  | decide +kernel

theorem ok_root_1_10_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l suffix4161 = some suffix4194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4194
  | decide +kernel

theorem ok_root_1_10_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r suffix4194 = some suffix4227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 547, 547, 547, 579, 579, 579, 547, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 547, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4227
  | decide +kernel

theorem ok_root_1_10_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l suffix4227 = some suffix4260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l ([0, 579, 579, 835, 835, 579, 579, 835, 835, 579, 547, 835, 835, 579, 579, 835, 835, 579, 579, 835, 579, 579, 579, 835, 579, 579, 579, 835, 579, 579, 579, 835, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4260
  | decide +kernel

theorem ok_root_1_10_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r suffix4260 = some suffix4293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r ([0, 579, 579, 835, 835, 579, 579, 835, 835, 547, 547, 547, 547, 547, 547, 547, 547, 579, 579, 579, 579, 579, 579, 579, 579, 547, 547, 547, 547, 579, 547, 579, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix4293
  | decide +kernel

theorem ok_root_1_10_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l suffix4293 = some suffix4321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4321
  | decide +kernel

theorem ok_root_1_10_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r suffix4321 = some suffix4322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r ([4303984997876568070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4322
  | decide +kernel

theorem ok_root_1_10_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l suffix4322 = some suffix4341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l ([0, 579, 579, 835, 579, 579, 835, 835, 3933238499355924274, 579, 835, 579, 579, 579, 579, 835, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4341
  | decide +kernel

theorem ok_root_1_10_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r suffix4341 = some suffix4342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r ([4610133161128120446] ++ tail) = some tail from by
      intro tail
      rfl) suffix4342
  | decide +kernel

theorem ok_root_1_10_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l suffix4342 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l ([0, 579, 579, 579, 547, 579, 579, 579, 579, 579, 547, 579, 547, 579, 579, 579, 547, 579, 399, 579, 579, 579, 579, 579, 579, 399, 399, 579, 547, 579, 399, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root_1_10_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r suffix4375 = some suffix4408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r ([0, 547, 547, 547, 547, 579, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 399, 547, 547, 547, 579, 579, 547, 547, 399, 399, 547, 315, 399, 399, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix4408
  | decide +kernel

theorem ok_root_1_10_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l suffix4408 = some suffix4441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l ([0, 579, 547, 835, 547, 579, 547, 835, 547, 835, 547, 835, 547, 835, 547, 835, 547, 579, 547, 835, 547, 579, 579, 835, 579, 835, 547, 835, 547, 579, 547, 835, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix4441
  | decide +kernel

theorem ok_root_1_10_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r suffix4441 = some suffix4474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r ([0, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 547, 315, 547, 547, 547, 547, 547, 547, 547, 315, 547, 315, 547, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix4474
  | decide +kernel

theorem ok_root_1_10_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l suffix4474 = some suffix4507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l ([0, 579, 579, 579, 579, 579, 579, 3752716110781225114, 579, 579, 579, 3553823107900775042, 579, 3626329311004334498, 579, 3626294160966818234, 3779693693770930338, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3617436469422987698, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4507
  | decide +kernel

theorem ok_root_1_10_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r suffix4507 = some suffix4540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r ([0, 579, 579, 579, 547, 579, 579, 579, 579, 579, 579, 547, 547, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 547, 579, 579, 579, 579] ++ tail) = some tail from by
      intro tail
      rfl) suffix4540
  | decide +kernel

theorem ok_root_1_10_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l suffix4540 = some suffix4573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l ([0, 835, 579, 835, 835, 3743673761488967866, 835, 835, 835, 835, 835, 835, 835, 3617243015589927378, 3770646946432161986, 835, 835, 579, 579, 835, 579, 3716775265993496786, 579, 835, 835, 835, 579, 835, 835, 3608394120139119042, 579, 835, 835] ++ tail) = some tail from by
      intro tail
      rfl) suffix4573
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
