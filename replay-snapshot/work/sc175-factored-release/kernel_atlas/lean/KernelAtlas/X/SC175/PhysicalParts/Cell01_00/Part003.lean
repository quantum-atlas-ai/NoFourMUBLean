import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_00.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_4_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.l T5_9.l.r suffix2875 = some suffix2876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.l T5_9.l.r ([279220025770211338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2876
  | decide +kernel

theorem ok_root_8_4_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.l suffix2876 = some suffix2877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.l ([1814929172473049438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2877
  | decide +kernel

theorem ok_root_8_4_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.r suffix2877 = some suffix2878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.r ([927737998575523234] ++ tail) = some tail from by
      intro tail
      rfl) suffix2878
  | decide +kernel

theorem ok_root_8_4_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_4.l T5_9.l suffix2591 = some suffix2878 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_8.r T4_4.l T5_9.l suffix2592 = some suffix2878
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2799)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2624)
            · exact ok_root_8_4_9_b4_b0
            · exact ok_root_8_4_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2626)
            · exact ok_root_8_4_9_b4_b2
            · exact ok_root_8_4_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_8_4_9_b4_b4
            · exact ok_root_8_4_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_8_4_9_b4_b6
            · exact ok_root_8_4_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_8_4_9_b4_b8
            · exact ok_root_8_4_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
            · exact ok_root_8_4_9_b4_b10
            · exact ok_root_8_4_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
            · exact ok_root_8_4_9_b4_b12
            · exact ok_root_8_4_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2798)
            · exact ok_root_8_4_9_b4_b14
            · exact ok_root_8_4_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2800)
            · exact ok_root_8_4_9_b4_b16
            · exact ok_root_8_4_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
            · exact ok_root_8_4_9_b4_b18
            · exact ok_root_8_4_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_8_4_9_b4_b20
            · exact ok_root_8_4_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_8_4_9_b4_b22
            · exact ok_root_8_4_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_8_4_9_b4_b24
            · exact ok_root_8_4_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_8_4_9_b4_b26
            · exact ok_root_8_4_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
            · exact ok_root_8_4_9_b4_b28
            · exact ok_root_8_4_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_8_4_9_b4_b30
            · exact ok_root_8_4_9_b4_b31

theorem ok_root_8_4_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_4.l T5_9.r suffix2878 = some suffix2892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_4.l T5_9.r ([0, 45033265563031826, 585464937379919658, 8828426847783458, 8626271427578522, 306241546090813610, 8898649538026002, 8556297271237194, 8907883000953170, 17, 207162101514324282, 702557708421879698, 8837188631509402, 315248719693240354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2892
  | decide +kernel

theorem ok_root_8_4_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_4.r T5_9.l suffix2892 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_4.r T5_9.l ([0, 2993825926455513094, 1859798119953199814, 2669988656252448966, 2606508270298329294, 1463227205910787154, 2778215235989368838, 1985942306749469390, 2517015802888933382, 1562745211178586878] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel

theorem ok_root_8_4_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_4.r T5_9.r suffix2902 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_4.r T5_9.r ([0, 882701967690471074, 423335556500322194, 1238485712009328034, 828658789534766658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_8_4_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_4.l T5_9.l suffix2907 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_4.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_8_4_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_4.l T5_9.r suffix2907 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_4.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_8_4_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_4.r T5_9.l suffix2907 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_4.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_8_4_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_4.r T5_9.r suffix2907 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_4.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_8_4_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_4.l T5_9.l suffix2907 = some suffix2917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_4.l T5_9.l ([0, 980727632834041634, 44524061949786546, 1687783617637381178, 611977357300709282, 621406168379553090, 8899130016979106, 1625427032806519422, 576457841112380970, 620975949516633618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2917
  | decide +kernel

theorem ok_root_8_4_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_4.l T5_9.r suffix2917 = some suffix2918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_4.l T5_9.r ([8424656146315874] ++ tail) = some tail from by
      intro tail
      rfl) suffix2918
  | decide +kernel

theorem ok_root_8_4_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_4.r T5_9.l suffix2918 = some suffix2919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_4.r T5_9.l ([2084381362017530414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2919
  | decide +kernel

theorem ok_root_8_4_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_4.r T5_9.r suffix2919 = some suffix2920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_4.r T5_9.r ([639130484143274258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2920
  | decide +kernel

theorem ok_root_8_4_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_4.l T5_9.l suffix2920 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_4.l T5_9.l ([1841968843819741302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_8_4_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_4.l T5_9.r suffix2921 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_4.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_8_4_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_4.r T5_9.l suffix2921 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_4.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_8_4_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_4.r T5_9.r suffix2921 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_4.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_8_4_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_4.l T5_9.l suffix2921 = some suffix2935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_4.l T5_9.l ([0, 1724874369055142726, 17, 1643668735462982866, 981780516463126266, 2219839216747131686, 1598597554674709786, 1454658923485778750, 1274514646693614754, 630500234701723466, 1950001470828491262, 1220471408089765138, 1796588812788098346, 1472628706629481642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2935
  | decide +kernel

theorem ok_root_8_4_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_4.l T5_9.r suffix2935 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_4.l T5_9.r ([423334334208079954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_8_4_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_4.r T5_9.l suffix2936 = some suffix2937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_4.r T5_9.l ([2534950453183287750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2937
  | decide +kernel

theorem ok_root_8_4_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_4.r T5_9.r suffix2937 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_4.r T5_9.r ([1679380872764282442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_8_4_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_4.l T5_9.l suffix2938 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_4.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_8_4_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_4.l T5_9.r suffix2938 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_4.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_8_4_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_4.r T5_9.l suffix2938 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_4.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_8_4_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_4.r T5_9.r suffix2938 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_4.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_8_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_4.l T5_9.l suffix2938 = some suffix2943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_4.l T5_9.l ([0, 954759630942704810, 270212775093327802, 1715867530133574062, 927737930023777634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2943
  | decide +kernel

theorem ok_root_8_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_4.l T5_9.r suffix2943 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_4.l T5_9.r ([8643760736114866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_8_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_4.r T5_9.l suffix2944 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_4.r T5_9.l ([2138836743019401222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_8_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_4.r T5_9.r suffix2945 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_4.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_8_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_4.v).add T5_9.v) T1_1 T2_0 T3_8 T4_4 T5_9 suffix2588 = some suffix2945 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_8 T4_4 T5_9 suffix2589 = some suffix2945
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_8_4_9_b0
            · exact ok_root_8_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_8_4_9_b2
            · exact ok_root_8_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_8_4_9_b4
            · exact ok_root_8_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
            · exact ok_root_8_4_9_b6
            · exact ok_root_8_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
            · exact ok_root_8_4_9_b8
            · exact ok_root_8_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
            · exact ok_root_8_4_9_b10
            · exact ok_root_8_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
            · exact ok_root_8_4_9_b12
            · exact ok_root_8_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
            · exact ok_root_8_4_9_b14
            · exact ok_root_8_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
            · exact ok_root_8_4_9_b16
            · exact ok_root_8_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
            · exact ok_root_8_4_9_b18
            · exact ok_root_8_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
            · exact ok_root_8_4_9_b20
            · exact ok_root_8_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
            · exact ok_root_8_4_9_b22
            · exact ok_root_8_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
            · exact ok_root_8_4_9_b24
            · exact ok_root_8_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
            · exact ok_root_8_4_9_b26
            · exact ok_root_8_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
            · exact ok_root_8_4_9_b28
            · exact ok_root_8_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_8_4_9_b30
            · exact ok_root_8_4_9_b31

theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix2945 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_10 ([0, 8828306081315834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix2947 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix2372 = some suffix2947 := by
  have h12 : allH [] run_root_8_4 suffix2947 = some suffix2947 := rfl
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

theorem ok_root_8_5 : run_root_8 T4_5 suffix2947 = some suffix2949 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2949
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix2949 = some suffix2949 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2949
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix2949 = some suffix2949 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2949
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2949 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([3933771134422800938, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix2951 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 0, 3116497772575738866, 4526834529310079730, 0, 4607786920115136002, 0, 2594079186166402190, 17, 0, 4607259055049337342, 17, 3634411189613464538, 2801245551018716222, 17, 3986033121504190286, 0, 0, 3607390201935964370, 4607373959653554946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix2971 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 0, 2467979298232560570, 17, 3017418384227765242, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix2977 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 2206771786474015618, 1891582208958016622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix147 = some suffix2980 := by
  have h12 : allH [] run_root_8 suffix2980 = some suffix2980 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add v.v) T1_1 T2_0 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix2980 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix2980 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix2980 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([2485995764300568578, 0, 2343072024944974370, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_3.v).add v.v) T1_1 T2_0 T3_9 T4_3 v

theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix2984 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix2984 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix2984 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix2984 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix2984 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix2984 = some suffix2985 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_5 ([3941377469038736906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2985
  | decide +kernel

theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix2985 = some suffix2986 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_6 ([3296642489966002998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2986
  | decide +kernel

theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix2986 = some suffix2990 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_7 ([0, 3553348522932295450, 3706470661163820274, 3625405859172590602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2990
  | decide +kernel

theorem ok_root_9_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_8.l suffix2991 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_8.l ([0, 2927743861365152570, 3571362646387685570, 3395722415647668754, 3422787779304626842, 3499305138006161498, 3251607390403533226, 3323664727061903930, 3189040308981602730, 3215578748489415026, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_9_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_8.r suffix3002 = some suffix3020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_8.r ([0, 2171825047306509422, 2630726102351354842, 1244703554011143750, 2846942521500638106, 1991984093788642558, 2432251660240968734, 618545657103654734, 2756492769265458190, 1541396003612007990, 2235195997372291946, 736710830019583462, 2523276685357357922, 1596335331672595678, 1946539813603646466, 7005321935748846, 2360870429788216250, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3020
  | decide +kernel

theorem ok_root_9_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_8.l suffix3020 = some suffix3042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_8.l ([0, 3769520858176894810, 3715477705681721386, 3994700676362208658, 4084772600273880522, 3625405618795731290, 3832571004044761050, 3697463375565129466, 3580369914043623370, 3931650470230640002, 3526326538403043562, 3742499157258135402, 4012715178323572250, 4039736699239159522, 4607453400757469862, 9, 4264916212532057682, 3877607369576875450, 3769521064595142266, 4490096541315801638, 3652427268321826906, 4057750912705123794] ++ tail) = some tail from by
      intro tail
      rfl) suffix3042
  | decide +kernel

theorem ok_root_9_3_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l suffix3043 = some suffix3076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 3458772406863190834, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3076
  | decide +kernel

theorem ok_root_9_3_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r suffix3076 = some suffix3109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r ([0, 111, 155, 155, 155, 2423841504893082926, 1586835954528689846, 155, 155, 111, 155, 111, 155, 111, 1181398149554544638, 111, 155, 111, 155, 111, 155, 111, 1290195955378822814, 111, 155, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3109
  | decide +kernel

theorem ok_root_9_3_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l suffix3109 = some suffix3142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l ([0, 111, 155, 783, 155, 3850585372422273154, 3742498994367412626, 783, 783, 111, 111, 227, 155, 111, 111, 227, 227, 111, 111, 4607453237062517702, 155, 111, 111, 4490095987457357258, 783, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3142
  | decide +kernel

theorem ok_root_9_3_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r suffix3142 = some suffix3175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 155, 155, 155, 155, 111, 111, 111, 155, 111, 111, 111, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix3175
  | decide +kernel

theorem ok_root_9_3_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l suffix3175 = some suffix3176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l ([3314841936820443890] ++ tail) = some tail from by
      intro tail
      rfl) suffix3176
  | decide +kernel

theorem ok_root_9_3_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r suffix3176 = some suffix3177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r ([2324955702734363838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3177
  | decide +kernel

theorem ok_root_9_3_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l suffix3177 = some suffix3210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l ([0, 1243, 1243, 1243, 783, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 783, 1243, 1243, 1243, 1243, 9, 3688763194483939850, 4237894520010225506, 4282930310527686730, 9, 9, 9, 1243, 111, 111, 4111793944865339178, 1243, 9, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix3210
  | decide +kernel

theorem ok_root_9_3_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r suffix3210 = some suffix3243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r ([0, 1243, 2496039471540083982, 783, 155, 1243, 1243, 1243, 1243, 1243, 1243, 783, 783, 1243, 1243, 1243, 783, 1531, 2208525238600211662, 783, 783, 3036400706249562978, 2415488657281522814, 1243, 1243, 111, 1531, 783, 783, 1243, 1243, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix3243
  | decide +kernel

theorem ok_root_9_3_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l suffix3243 = some suffix3276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3276
  | decide +kernel

theorem ok_root_9_3_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r suffix3276 = some suffix3309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r ([0, 111, 111, 111, 111, 111, 960730898360639486, 111, 1113580829936238590, 111, 111, 111, 111, 111, 21, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3309
  | decide +kernel

theorem ok_root_9_3_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l suffix3309 = some suffix3342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 227, 227, 111, 111, 111, 111, 111, 111, 227, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3342
  | decide +kernel

theorem ok_root_9_3_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r suffix3342 = some suffix3375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r ([0, 111, 155, 155, 155, 111, 155, 227, 155, 111, 111, 111, 227, 111, 227, 227, 227, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3375
  | decide +kernel

theorem ok_root_9_3_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l suffix3375 = some suffix3398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 17, 1243, 111, 111, 111, 3215578327163476834, 111, 111, 111, 111, 9, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3398
  | decide +kernel

theorem ok_root_9_3_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r suffix3398 = some suffix3399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r ([1865167139657227830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3399
  | decide +kernel

theorem ok_root_9_3_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l suffix3399 = some suffix3432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l ([0, 227, 227, 227, 227, 1243, 1243, 227, 227, 227, 111, 227, 227, 227, 227, 227, 227, 111, 111, 111, 111, 9, 1243, 1243, 227, 111, 111, 111, 111, 3643419991292475650, 111, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix3432
  | decide +kernel

theorem ok_root_9_3_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r suffix3432 = some suffix3465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r ([0, 227, 1243, 227, 227, 1243, 1243, 227, 1243, 227, 227, 227, 227, 227, 1243, 227, 227, 111, 111, 111, 227, 1243, 1243, 227, 1243, 111, 111, 111, 111, 111, 1243, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix3465
  | decide +kernel

theorem ok_root_9_3_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l suffix3465 = some suffix3497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3497
  | decide +kernel

theorem ok_root_9_3_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r suffix3497 = some suffix3530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r ([0, 111, 111, 111, 111, 111, 998085875436887702, 111, 1115407614746828318, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 719490932323393174, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3530
  | decide +kernel

theorem ok_root_9_3_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l suffix3530 = some suffix3563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 4607734111414400090, 4185094391818147114, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 9, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3563
  | decide +kernel

theorem ok_root_9_3_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r suffix3563 = some suffix3596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r ([0, 111, 155, 155, 155, 111, 155, 3271944904003942074, 155, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 111, 1382046542039194298, 2813412769369794114, 1949324172842330074, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3596
  | decide +kernel

theorem ok_root_9_3_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l suffix3596 = some suffix3597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l ([2991391330241878626] ++ tail) = some tail from by
      intro tail
      rfl) suffix3597
  | decide +kernel

theorem ok_root_9_3_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r suffix3597 = some suffix3598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r ([1839546840207334510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3598
  | decide +kernel

theorem ok_root_9_3_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l suffix3598 = some suffix3619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l ([0, 9, 9, 9, 9, 9, 9, 111, 111, 111, 111, 9, 9, 9, 9, 111, 9, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix3619
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
