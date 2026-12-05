import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_04.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_1.r suffix3011 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

theorem ok_root_8_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_1.l suffix3011 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

theorem ok_root_8_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_1.r suffix3011 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

theorem ok_root_8_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_1.l suffix3011 = some suffix3025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_1.l ([0, 2633748170515645142, 2264602534635783158, 13, 2372847255245734494, 2579757751553606454, 2912909774878957926, 13, 2696798565449761358, 2777749009549697846, 2814041689267560590, 2867926555180040662, 2489615390379459414, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3025
  | decide +kernel

theorem ok_root_8_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_1.r suffix3025 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_1.r ([2786773800931730294] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_8_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_1.l suffix3026 = some suffix3027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_1.l ([2750895018530816006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3027
  | decide +kernel

theorem ok_root_8_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_1.r suffix3027 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_1.r ([2949123290027376814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_8_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_1.l suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_8_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_1.r suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_8_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_1.l suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_8_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_1.r suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_8_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_1.l suffix3028 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_1.l ([2885818281009717254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_8_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_1.r suffix3029 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_1.r ([3012147296556605614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_8_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_1.l suffix3030 = some suffix3031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_1.l ([2849618552571871238] ++ tail) = some tail from by
      intro tail
      rfl) suffix3031
  | decide +kernel

theorem ok_root_8_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_1.r suffix3031 = some suffix3032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_1.r ([2966944724086759430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3032
  | decide +kernel

theorem ok_root_8_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_4.v).add T5_1.v) T1_1 T2_4 T3_8 T4_4 T5_1 suffix2678 = some suffix3032 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_8 T4_4 T5_1 suffix2679 = some suffix3032
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
            · exact ok_root_8_4_1_b0
            · exact ok_root_8_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_8_4_1_b2
            · exact ok_root_8_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
            · exact ok_root_8_4_1_b4
            · exact ok_root_8_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
            · exact ok_root_8_4_1_b6
            · exact ok_root_8_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_8_4_1_b8
            · exact ok_root_8_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_8_4_1_b10
            · exact ok_root_8_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3007)
            · exact ok_root_8_4_1_b12
            · exact ok_root_8_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3009)
            · exact ok_root_8_4_1_b14
            · exact ok_root_8_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_8_4_1_b16
            · exact ok_root_8_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_8_4_1_b18
            · exact ok_root_8_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_8_4_1_b20
            · exact ok_root_8_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
            · exact ok_root_8_4_1_b22
            · exact ok_root_8_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_8_4_1_b24
            · exact ok_root_8_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_8_4_1_b26
            · exact ok_root_8_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
            · exact ok_root_8_4_1_b28
            · exact ok_root_8_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_8_4_1_b30
            · exact ok_root_8_4_1_b31

theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix3032 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_2 ([0, 3021066534645736390, 3084363220142899470] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix3035 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix3035 = some suffix3036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3036
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix2355 = some suffix3036 := by
  have h12 : allH [] run_root_8_4 suffix3036 = some suffix3036 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

theorem ok_root_8_5 : run_root_8 T4_5 suffix3036 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 2912849301340741638, 3237292247920295942] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix110 = some suffix3039 := by
  have h12 : allH [] run_root_8 suffix3039 = some suffix3039 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add v.v) T1_1 T2_4 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix3039 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix3039 = some suffix3043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 1712103934187707910, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3043
  | decide +kernel

noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_3.v).add v.v) T1_1 T2_4 T3_9 T4_3 v

theorem ok_root_9_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_0.l suffix3044 = some suffix3057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_0.l ([0, 4969043881577042, 0, 275, 275, 275, 275, 0, 275, 17, 0, 21, 4818351817042250] ++ tail) = some tail from by
      intro tail
      rfl) suffix3057
  | decide +kernel

theorem ok_root_9_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_0.r suffix3057 = some suffix3181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_0.r ([0, 1802502523790040878, 2316488244029562126, 0, 1568290048791822334, 1901850322289041094, 275, 275, 275, 275, 17, 17, 275, 275, 275, 275, 331, 331, 275, 275, 275, 275, 331, 331, 275, 275, 275, 275, 0, 2172364757623905638, 275, 2325609972655725774, 275, 2082486176085712198, 17, 275, 275, 275, 2568575817307135030, 331, 275, 331, 275, 1632820477934181766, 331, 275, 331, 275, 2235959720437357614, 1032717617837645806, 1794212025669262726, 17, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 17, 17, 9, 0, 275, 3369728153487415906, 275, 9, 17, 275, 9, 275, 9, 9, 9, 9, 2396538299498896614, 2622311312964721626, 0, 331, 331, 331, 275, 656066961268023102, 331, 331, 331, 0, 331, 331, 331, 331, 1363070070913244502, 9, 331, 331, 331, 21, 620134741252775510, 0, 331, 331, 1920883393864670278, 819802423788951650, 9, 9, 331, 331, 331, 0, 331, 331, 9, 9, 331, 9, 9, 331, 331, 331, 167365525379333174, 1938950500305214322] ++ tail) = some tail from by
      intro tail
      rfl) suffix3181
  | decide +kernel

theorem ok_root_9_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_3.r T5_0.l suffix3181 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_3.r T5_0.l ([0, 1235512381391244146, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 1461026313647024674, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 618580840306953758, 744971900314545294, 2306397159465601242, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 2243848141506873290, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 4534282192591158, 388048438323549842, 21, 0, 275, 275, 275, 21, 275, 275, 275, 21, 21, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 21, 5250192731129294, 0, 275, 275, 21, 275, 409834738455180866, 275, 275, 21, 5728712305620626, 21, 379175655117419830, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 622721998534997078, 5588464623822050, 275, 5513895429785838, 5883670165546682] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_9_3_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix3332 = some suffix3365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3365
  | decide +kernel

theorem ok_root_9_3_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix3365 = some suffix3398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3398
  | decide +kernel

theorem ok_root_9_3_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix3398 = some suffix3431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3431
  | decide +kernel

theorem ok_root_9_3_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix3431 = some suffix3464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3464
  | decide +kernel

theorem ok_root_9_3_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix3464 = some suffix3485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3485
  | decide +kernel

theorem ok_root_9_3_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix3485 = some suffix3510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3510
  | decide +kernel

theorem ok_root_9_3_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix3510 = some suffix3541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3541
  | decide +kernel

theorem ok_root_9_3_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix3541 = some suffix3574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3574
  | decide +kernel

theorem ok_root_9_3_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix3574 = some suffix3607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3607
  | decide +kernel

theorem ok_root_9_3_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix3607 = some suffix3640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3640
  | decide +kernel

theorem ok_root_9_3_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix3640 = some suffix3673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3673
  | decide +kernel

theorem ok_root_9_3_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix3673 = some suffix3706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3706
  | decide +kernel

theorem ok_root_9_3_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix3706 = some suffix3729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3729
  | decide +kernel

theorem ok_root_9_3_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix3729 = some suffix3754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3754
  | decide +kernel

theorem ok_root_9_3_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix3754 = some suffix3787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3787
  | decide +kernel

theorem ok_root_9_3_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix3787 = some suffix3820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3820
  | decide +kernel

theorem ok_root_9_3_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix3820 = some suffix3849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 331, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3849
  | decide +kernel

theorem ok_root_9_3_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix3849 = some suffix3882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 331, 275, 275, 331, 21, 275, 275, 275, 331, 275, 275, 275, 331, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3882
  | decide +kernel

theorem ok_root_9_3_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix3882 = some suffix3913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3913
  | decide +kernel

theorem ok_root_9_3_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix3913 = some suffix3946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3946
  | decide +kernel

theorem ok_root_9_3_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix3946 = some suffix3951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3951
  | decide +kernel

theorem ok_root_9_3_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix3951 = some suffix3952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r ([7992817566039646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3952
  | decide +kernel

theorem ok_root_9_3_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix3952 = some suffix3963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3963
  | decide +kernel

theorem ok_root_9_3_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix3963 = some suffix3992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix3992
  | decide +kernel

theorem ok_root_9_3_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix3992 = some suffix4025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 275, 275, 275, 21, 275, 275, 275, 356340452862670602, 331, 275, 275, 144816693673392194, 9, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4025
  | decide +kernel

theorem ok_root_9_3_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix4025 = some suffix4058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 331, 275, 275, 275, 275, 275, 275, 331, 331, 275, 275, 275, 9, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4058
  | decide +kernel

theorem ok_root_9_3_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix4058 = some suffix4091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4091
  | decide +kernel

theorem ok_root_9_3_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix4091 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_9_3_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix4124 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 21, 275, 275, 9, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_9_3_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix4141 = some suffix4166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 9, 275, 275, 275, 275, 9, 9, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4166
  | decide +kernel

theorem ok_root_9_3_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix4166 = some suffix4197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4197
  | decide +kernel

theorem ok_root_9_3_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix4197 = some suffix4230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix4230
  | decide +kernel

theorem ok_root_9_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.l T4_3.r T5_0.r suffix3331 = some suffix4230 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.l T4_3.r T5_0.r suffix3332 = some suffix4230
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
            · exact ok_root_9_3_0_b3_b0
            · exact ok_root_9_3_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3431)
            · exact ok_root_9_3_0_b3_b2
            · exact ok_root_9_3_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
            · exact ok_root_9_3_0_b3_b4
            · exact ok_root_9_3_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3541)
            · exact ok_root_9_3_0_b3_b6
            · exact ok_root_9_3_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
            · exact ok_root_9_3_0_b3_b8
            · exact ok_root_9_3_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
            · exact ok_root_9_3_0_b3_b10
            · exact ok_root_9_3_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_9_3_0_b3_b12
            · exact ok_root_9_3_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
            · exact ok_root_9_3_0_b3_b14
            · exact ok_root_9_3_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3992)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
            · exact ok_root_9_3_0_b3_b16
            · exact ok_root_9_3_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3913)
            · exact ok_root_9_3_0_b3_b18
            · exact ok_root_9_3_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3951)
            · exact ok_root_9_3_0_b3_b20
            · exact ok_root_9_3_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3963)
            · exact ok_root_9_3_0_b3_b22
            · exact ok_root_9_3_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
            · exact ok_root_9_3_0_b3_b24
            · exact ok_root_9_3_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_9_3_0_b3_b26
            · exact ok_root_9_3_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_9_3_0_b3_b28
            · exact ok_root_9_3_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
            · exact ok_root_9_3_0_b3_b30
            · exact ok_root_9_3_0_b3_b31

theorem ok_root_9_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_0.l suffix4230 = some suffix4230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4230
  | decide +kernel

theorem ok_root_9_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_0.r suffix4230 = some suffix4231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_0.r ([645944058828561510] ++ tail) = some tail from by
      intro tail
      rfl) suffix4231
  | decide +kernel

theorem ok_root_9_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_0.l suffix4231 = some suffix4235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_0.l ([0, 21, 1271268535130721334, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4235
  | decide +kernel

theorem ok_root_9_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_0.r suffix4235 = some suffix4278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_0.r ([0, 321589221859360766, 1087358599899913846, 51602276662562614, 213845663824420862, 1586190159026593318, 2055025435061787806, 59465985921903146, 1613515033038298510, 1298658805931843014, 21, 7716770292018502, 21, 1182425751966719182, 0, 275, 275, 275, 275, 275, 275, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4278
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
