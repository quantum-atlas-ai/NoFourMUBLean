import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_00.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_8.l suffix2826 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_8.l ([4517117738796549882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_9_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_8.r suffix2827 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_9.r T4_8.r T5_8.r ([0, 21, 21, 21, 4255908857530935402, 3859592399082056090, 4526124432070621394, 21, 4607356702291674546, 4219880420409141194, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_9_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_8.l suffix2839 = some suffix2840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_8.l ([4392560765679820806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2840
  | decide +kernel

theorem ok_root_9_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_8.r suffix2840 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_8.l T5_8.r ([0, 3879721295456358406, 4041806515557761030, 4464556074396024838, 4158399749838508038, 3708760697161052166, 4167381139247124622, 4365520837582561286, 4014899301127798790, 4608042891425349966, 4608539612647952398, 3681976122023759878, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_9_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_8.l suffix2853 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_9_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_8.r suffix2853 = some suffix2854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.l T4_8.r T5_8.r ([4203268850884363802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2854
  | decide +kernel

theorem ok_root_9_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_8.l suffix2854 = some suffix2855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_8.l ([4608715406698504214] ++ tail) = some tail from by
      intro tail
      rfl) suffix2855
  | decide +kernel

theorem ok_root_9_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_8.r suffix2855 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_8.l T5_8.r ([0, 21, 21, 21, 4303120289185267718, 21, 4608591737368649990, 4609443580776562718, 21, 3880098857978052614, 4284869185557700614, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_9_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_8.l suffix2867 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_9_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_8.r suffix2867 = some suffix2870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_9.r T4_8.r T5_8.r ([0, 4607928353346224958, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2870
  | decide +kernel

theorem ok_root_9_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_9.v).add T4_8.v).add T5_8.v) T1_4 T2_0 T3_9 T4_8 T5_8 suffix2276 = some suffix2870 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_9 T4_8 T5_8 suffix2277 = some suffix2870
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_9_8_8_b0
            · exact ok_root_9_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
            · exact ok_root_9_8_8_b2
            · exact ok_root_9_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_9_8_8_b4
            · exact ok_root_9_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
            · exact ok_root_9_8_8_b6
            · exact ok_root_9_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_9_8_8_b8
            · exact ok_root_9_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_9_8_8_b10
            · exact ok_root_9_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_9_8_8_b12
            · exact ok_root_9_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_9_8_8_b14
            · exact ok_root_9_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
            · exact ok_root_9_8_8_b16
            · exact ok_root_9_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_9_8_8_b18
            · exact ok_root_9_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
            · exact ok_root_9_8_8_b20
            · exact ok_root_9_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_9_8_8_b22
            · exact ok_root_9_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_9_8_8_b24
            · exact ok_root_9_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_9_8_8_b26
            · exact ok_root_9_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_9_8_8_b28
            · exact ok_root_9_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
            · exact ok_root_9_8_8_b30
            · exact ok_root_9_8_8_b31

theorem ok_root_9_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_9.l suffix2871 = some suffix2884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_9.l ([0, 4122835789596872710, 3700358664250904582, 4608372117748428878, 3807979629889712390, 4384044074608099334, 13, 4608450733693190486, 4600462605456748550, 3897893465713881094, 4096025066354892806, 4500760226666917894, 4177283222708031494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2884
  | decide +kernel

theorem ok_root_9_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_9.r suffix2884 = some suffix2887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.l T4_8.l T5_9.r ([0, 2264445018615837970, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2887
  | decide +kernel

theorem ok_root_9_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_9.l suffix2887 = some suffix2892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_9.l ([0, 4607357314515039230, 3199220937211385482, 4607532511796069474, 4608138745378125018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2892
  | decide +kernel

theorem ok_root_9_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_9.r suffix2892 = some suffix2894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.l T4_8.r T5_9.r ([0, 2498012108227082594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2894
  | decide +kernel

theorem ok_root_9_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_9.l suffix2894 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_9.l ([4483007979882891238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_9_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_9.r suffix2895 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_9_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_9.l suffix2895 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_9.l ([0, 21, 4608327021194888658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_9_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_9.r suffix2898 = some suffix2899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_9.r T4_8.r T5_9.r ([3299036266295381062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2899
  | decide +kernel

theorem ok_root_9_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_9.l suffix2899 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_9.l ([4492763868744298502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_9_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_9.r suffix2900 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_9_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_9.l suffix2900 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_9_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_9.r suffix2900 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_9_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_9.l suffix2900 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_9.l ([4609786103416742310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_9_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_9.r suffix2901 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_9_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_9.l suffix2901 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_9.l ([4608907682473944578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_9_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_9.r suffix2902 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_9.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_9_8_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l suffix2903 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 955, 511, 511, 511, 955, 511, 1239, 511, 955, 955, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_8_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r suffix2936 = some suffix2967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 955, 511, 511, 955, 511, 955, 955, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2967
  | decide +kernel

theorem ok_root_9_8_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l suffix2967 = some suffix3000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 511, 511, 955, 955, 955, 511, 955, 955, 955, 511, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3000
  | decide +kernel

theorem ok_root_9_8_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r suffix3000 = some suffix3032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 511, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3032
  | decide +kernel

theorem ok_root_9_8_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l suffix3032 = some suffix3065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l ([0, 1239, 1239, 955, 955, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 955, 1239, 1239, 1239, 1239, 511, 511, 955, 511, 1239, 1239, 1239, 955, 1239, 511, 955, 955, 1239, 1239, 1239, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3065
  | decide +kernel

theorem ok_root_9_8_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r suffix3065 = some suffix3082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r ([0, 13, 955, 13, 955, 13, 1239, 511, 511, 511, 955, 511, 511, 511, 955, 1239, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3082
  | decide +kernel

theorem ok_root_9_8_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l suffix3082 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1239, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_9_8_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r suffix3115 = some suffix3146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3146
  | decide +kernel

theorem ok_root_9_8_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l suffix3146 = some suffix3147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l ([3762978964892856326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3147
  | decide +kernel

theorem ok_root_9_8_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r suffix3147 = some suffix3148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r ([3165024173109874694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3148
  | decide +kernel

theorem ok_root_9_8_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l suffix3148 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l ([4221660966686633990] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_9_8_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r suffix3149 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r ([2867334701415133902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_9_8_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l suffix3150 = some suffix3151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l ([4078160025324797958] ++ tail) = some tail from by
      intro tail
      rfl) suffix3151
  | decide +kernel

theorem ok_root_9_8_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r suffix3151 = some suffix3152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r ([3664707592735985670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3152
  | decide +kernel

theorem ok_root_9_8_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l suffix3152 = some suffix3177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l ([0, 1239, 955, 955, 955, 1239, 1239, 1239, 955, 955, 955, 955, 955, 1239, 955, 955, 955, 1239, 1239, 1239, 955, 1239, 1239, 1239, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3177
  | decide +kernel

theorem ok_root_9_8_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r suffix3177 = some suffix3178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r ([3956733334813366150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3178
  | decide +kernel

theorem ok_root_9_8_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l suffix3178 = some suffix3211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3211
  | decide +kernel

theorem ok_root_9_8_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r suffix3211 = some suffix3244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3244
  | decide +kernel

theorem ok_root_9_8_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l suffix3244 = some suffix3277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l ([0, 511, 511, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 955, 511, 955, 955, 511, 511, 955, 511, 511, 511, 955, 955, 511, 511, 955, 955, 511, 511, 667, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3277
  | decide +kernel

theorem ok_root_9_8_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r suffix3277 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r ([0, 511, 511, 511, 955, 511, 511, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_9_8_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l suffix3310 = some suffix3343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 1239, 1239, 1239, 955, 511, 511, 955, 511, 1239, 1239, 1239, 1239, 511, 511, 511, 511, 1239, 511, 1239, 1239, 511, 511, 511, 511, 1179, 1239, 667, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3343
  | decide +kernel

theorem ok_root_9_8_9_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r suffix3343 = some suffix3374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 955, 955, 511, 511, 511, 511, 1239, 955, 1239, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3374
  | decide +kernel

theorem ok_root_9_8_9_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l suffix3374 = some suffix3407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l ([0, 955, 511, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 667, 511, 667, 955, 667, 955, 955, 955, 667, 511, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix3407
  | decide +kernel

theorem ok_root_9_8_9_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r suffix3407 = some suffix3440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r ([0, 511, 511, 955, 955, 955, 955, 955, 955, 511, 511, 955, 955, 955, 955, 955, 955, 511, 511, 955, 955, 955, 955, 955, 955, 511, 511, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3440
  | decide +kernel

theorem ok_root_9_8_9_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l suffix3440 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 1239, 511, 3344408373926408198, 2885665390807887878, 3416185050725462022, 2777324522347426022, 3573977262685720582, 3209730698390269958, 1239, 3236532882943717382, 511, 511, 511, 511, 511, 511, 511, 511, 1179, 511, 2677894070478565894, 1876943486511477654, 1179, 1179, 667, 2453438805332455782] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_9_8_9_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r suffix3473 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 2102307679471923806, 1481268095786939342, 2760008018547200006, 2193178567137816734, 2633784611347361878, 1940731401196270078, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_9_8_9_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l suffix3505 = some suffix3538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l ([0, 955, 511, 955, 955, 955, 955, 955, 955, 9, 9, 9, 955, 1239, 955, 955, 955, 667, 511, 667, 955, 667, 511, 667, 667, 667, 1831446244832843106, 9, 955, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix3538
  | decide +kernel

theorem ok_root_9_8_9_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r suffix3538 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r ([0, 511, 511, 955, 955, 511, 511, 955, 955, 955, 5, 955, 955, 955, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 1165462989507942050, 557943009404827618, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_9_8_9_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l suffix3570 = some suffix3603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l ([0, 1239, 511, 1239, 1239, 1239, 1239, 1239, 1239, 1239, 3452810416029380614, 1239, 1239, 1239, 1239, 1239, 1239, 667, 511, 667, 511, 667, 1179, 667, 667, 667, 1179, 667, 667, 1179, 1179, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix3603
  | decide +kernel

theorem ok_root_9_8_9_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r suffix3603 = some suffix3635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 1239, 13, 1239, 1239, 3093071772157120518, 13, 1239, 2490266566130601990, 1239, 1239, 1239, 511, 511, 511, 511, 1239, 13, 1239, 1239, 1179, 1814946344221553406, 1239, 1535723630644368286, 2769084857315324342, 13, 1239, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3635
  | decide +kernel

theorem ok_root_9_8_9_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l suffix3635 = some suffix3668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l ([0, 667, 955, 955, 955, 1239, 955, 955, 955, 1239, 1239, 1239, 955, 1239, 1239, 1239, 955, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix3668
  | decide +kernel

theorem ok_root_9_8_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r suffix3668 = some suffix3701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1239, 1239, 955, 955, 511, 511, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1239, 1239, 667, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3701
  | decide +kernel

theorem ok_root_9_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_9.l suffix2902 = some suffix3701 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_9.l T4_8.l T5_9.l suffix2903 = some suffix3701
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3178)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_9_8_9_b16_b0
            · exact ok_root_9_8_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_9_8_9_b16_b2
            · exact ok_root_9_8_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
            · exact ok_root_9_8_9_b16_b4
            · exact ok_root_9_8_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_9_8_9_b16_b6
            · exact ok_root_9_8_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_9_8_9_b16_b8
            · exact ok_root_9_8_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_9_8_9_b16_b10
            · exact ok_root_9_8_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
            · exact ok_root_9_8_9_b16_b12
            · exact ok_root_9_8_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3177)
            · exact ok_root_9_8_9_b16_b14
            · exact ok_root_9_8_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3211)
            · exact ok_root_9_8_9_b16_b16
            · exact ok_root_9_8_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
            · exact ok_root_9_8_9_b16_b18
            · exact ok_root_9_8_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3343)
            · exact ok_root_9_8_9_b16_b20
            · exact ok_root_9_8_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_9_8_9_b16_b22
            · exact ok_root_9_8_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_9_8_9_b16_b24
            · exact ok_root_9_8_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
            · exact ok_root_9_8_9_b16_b26
            · exact ok_root_9_8_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
            · exact ok_root_9_8_9_b16_b28
            · exact ok_root_9_8_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_9_8_9_b16_b30
            · exact ok_root_9_8_9_b16_b31

theorem ok_root_9_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_9.r suffix3701 = some suffix3776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_9.l T4_8.l T5_9.r ([0, 1661647948762166658, 765458954556799282, 13, 2610249406220704398, 2121050475221480102, 1571225498229405218, 13, 2481127158613750694, 378298620747848218, 8985893493840786, 8617457370643582, 8520589072288934, 1400228064770263218, 0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 511, 955, 955, 955, 955, 955, 955, 511, 955, 955, 955, 955, 13, 955, 955, 9003305299406094, 765608377328383914, 207013463715437170, 8731780734835634, 1706613576651904554, 0, 955, 955, 955, 955, 955, 955, 1472673475960214366, 955, 1239, 955, 511, 243191026988210546, 955, 955, 955, 13, 955, 955, 738587084456556210, 955, 955, 1239, 955, 955, 405320201038707394] ++ tail) = some tail from by
      intro tail
      rfl) suffix3776
  | decide +kernel

theorem ok_root_9_8_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.l suffix3777 = some suffix3778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.l ([3886896066598237986] ++ tail) = some tail from by
      intro tail
      rfl) suffix3778
  | decide +kernel

theorem ok_root_9_8_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.r suffix3778 = some suffix3798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3798
  | decide +kernel

theorem ok_root_9_8_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.l suffix3798 = some suffix3798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3798
  | decide +kernel

theorem ok_root_9_8_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.r suffix3798 = some suffix3799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.r ([2190371181380365106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3799
  | decide +kernel

theorem ok_root_9_8_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.l suffix3799 = some suffix3824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.l ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3824
  | decide +kernel

theorem ok_root_9_8_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.r suffix3824 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_9_8_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.l suffix3851 = some suffix3852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.l ([3769520770286651842] ++ tail) = some tail from by
      intro tail
      rfl) suffix3852
  | decide +kernel

theorem ok_root_9_8_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.r suffix3852 = some suffix3853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.r ([2793075141639826566] ++ tail) = some tail from by
      intro tail
      rfl) suffix3853
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
