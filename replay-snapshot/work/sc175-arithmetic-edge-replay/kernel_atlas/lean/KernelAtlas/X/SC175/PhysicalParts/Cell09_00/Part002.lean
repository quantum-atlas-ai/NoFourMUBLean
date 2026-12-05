import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_5_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_11.l suffix2670 = some suffix2671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_11.l ([3691661546403784146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2671
  | decide +kernel

theorem ok_root_7_5_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_11.r suffix2671 = some suffix2671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_5.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2671
  | decide +kernel

theorem ok_root_7_5_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_11.l suffix2671 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_11.l ([0, 3935053915683612226, 4610707488231830986, 0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 967, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 0, 967, 435, 967, 967, 435, 967, 967, 435, 967, 967, 435, 967, 435, 435, 435, 21, 435, 967, 4610359064173131602, 435, 967, 967, 435, 967, 9, 0, 967, 967, 435, 435, 9, 9, 967, 967, 967, 435, 435, 967, 967, 435, 9, 435, 435, 435, 9, 9, 435, 435, 9, 3147547292317305918, 3002716893403473194, 4502982535064765142, 0, 967, 967, 435, 435, 967, 967, 435, 435, 375984594907272538, 967, 967, 967, 435, 2903712335248016834, 435, 435, 9, 9, 435, 435, 435, 1142097908124136538, 9, 9, 4575154100354990870, 2075181180702993154, 2687934312167844578, 9, 4529923834120333186, 0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 0, 435, 435, 435, 435, 435, 435, 435, 9, 2967209715867028510, 0, 435, 435, 435, 435, 435, 435, 3782150623225333394, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_7_5_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_11.r suffix2832 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_0.r T3_7.r T4_5.r T5_11.r ([0, 4610565695141877514, 4610715795306992722, 3512532393360513746, 21, 4610917778396030386, 3255589642779880178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_7_5_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_5.v).add T5_11.v) T1_9 T2_0 T3_7 T4_5 T5_11 suffix2002 = some suffix2839 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_0 T3_7 T4_5 T5_11 suffix2003 = some suffix2839
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
            · exact ok_root_7_5_11_b0
            · exact ok_root_7_5_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_7_5_11_b2
            · exact ok_root_7_5_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
            · exact ok_root_7_5_11_b4
            · exact ok_root_7_5_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
            · exact ok_root_7_5_11_b6
            · exact ok_root_7_5_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_7_5_11_b8
            · exact ok_root_7_5_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
            · exact ok_root_7_5_11_b10
            · exact ok_root_7_5_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
            · exact ok_root_7_5_11_b12
            · exact ok_root_7_5_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2472)
            · exact ok_root_7_5_11_b14
            · exact ok_root_7_5_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_7_5_11_b16
            · exact ok_root_7_5_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
            · exact ok_root_7_5_11_b18
            · exact ok_root_7_5_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_7_5_11_b20
            · exact ok_root_7_5_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_7_5_11_b22
            · exact ok_root_7_5_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2579)
            · exact ok_root_7_5_11_b24
            · exact ok_root_7_5_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_7_5_11_b26
            · exact ok_root_7_5_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
            · exact ok_root_7_5_11_b28
            · exact ok_root_7_5_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_7_5_11_b30
            · exact ok_root_7_5_11_b31

theorem ok_root_7_5 : run_root_7 T4_5 suffix140 = some suffix2839 := by
  have h12 : allH [] run_root_7_5 suffix2839 = some suffix2839 := rfl
  have h11 := prepend (f := run_root_7_5) ok_root_7_5_11 h12
  have h10 := prepend (f := run_root_7_5) ok_root_7_5_10 h11
  have h9 := prepend (f := run_root_7_5) ok_root_7_5_9 h10
  have h8 := prepend (f := run_root_7_5) ok_root_7_5_8 h9
  have h7 := prepend (f := run_root_7_5) ok_root_7_5_7 h8
  have h6 := prepend (f := run_root_7_5) ok_root_7_5_6 h7
  have h5 := prepend (f := run_root_7_5) ok_root_7_5_5 h6
  have h4 := prepend (f := run_root_7_5) ok_root_7_5_4 h5
  have h3 := prepend (f := run_root_7_5) ok_root_7_5_3 h4
  have h2 := prepend (f := run_root_7_5) ok_root_7_5_2 h3
  have h1 := prepend (f := run_root_7_5) ok_root_7_5_1 h2
  have h0 := prepend (f := run_root_7_5) ok_root_7_5_0 h1
  exact h0

noncomputable def run_root_7_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_6.v).add v.v) T1_9 T2_0 T3_7 T4_6 v

theorem ok_root_7_6_0 : run_root_7_6 T5_0 suffix2839 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_0 ([0, 2858492744200989210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_1 : run_root_7_6 T5_1 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_2 : run_root_7_6 T5_2 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_3 : run_root_7_6 T5_3 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_4 : run_root_7_6 T5_4 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_5 : run_root_7_6 T5_5 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_6 : run_root_7_6 T5_6 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_7 : run_root_7_6 T5_7 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_8 : run_root_7_6 T5_8 suffix2841 = some suffix2841 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2841
  | decide +kernel

theorem ok_root_7_6_9 : run_root_7_6 T5_9 suffix2841 = some suffix2844 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_9 ([0, 2017620306929535026, 734095154908810470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2844
  | decide +kernel

theorem ok_root_7_6_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_10.l suffix2845 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_10.l ([0, 2801246368115704766, 17, 2215778699715200274, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 17, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 2197764451806642846, 1963577086449542142, 995303960706511906, 0, 879, 879, 987, 879, 879, 879, 879, 879, 879, 879, 987, 879, 879, 879, 987, 879, 879, 879, 987, 879, 879, 879, 879, 879, 879, 879, 879, 879, 987, 879, 716080534735082890, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 17, 0, 879, 879, 879, 879, 879, 879, 879, 17, 17, 0, 879, 879, 879, 879, 987, 879, 879, 987, 879, 879, 879, 879, 879, 17, 1504209889620227602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_7_6_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l suffix2978 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l ([3287634904809964254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_7_6_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r suffix2979 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r ([3760873067469464238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_7_6_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l ([3071461847784842314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_7_6_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r suffix2981 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r ([3571712709069898810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_7_6_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l suffix2982 = some suffix3015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix3015
  | decide +kernel

theorem ok_root_7_6_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r suffix3015 = some suffix3048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r ([0, 879, 879, 879, 4409944665727439930, 879, 879, 879, 4608634864706033186, 879, 879, 879, 967, 587, 587, 587, 587, 879, 879, 879, 4382835089853228106, 879, 879, 879, 879, 879, 879, 879, 575, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix3048
  | decide +kernel

theorem ok_root_7_6_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l suffix3048 = some suffix3080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l ([0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 879, 587, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 879, 879, 987, 987] ++ tail) = some tail from by
      intro tail
      rfl) suffix3080
  | decide +kernel

theorem ok_root_7_6_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r suffix3080 = some suffix3113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r ([0, 987, 4391938925872039090, 987, 4355910000004089122, 987, 4608634692932531866, 987, 987, 987, 575, 987, 987, 587, 587, 987, 987, 987, 4355813363240002762, 987, 4328791636626793786, 987, 4608529088310318746, 987, 987, 575, 575, 987, 575, 879, 575, 987, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix3113
  | decide +kernel

theorem ok_root_7_6_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l suffix3113 = some suffix3114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l ([2720181832764531062] ++ tail) = some tail from by
      intro tail
      rfl) suffix3114
  | decide +kernel

theorem ok_root_7_6_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r suffix3114 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r ([3314973213521387766] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_7_6_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l suffix3115 = some suffix3116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l ([2431951173094777630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3116
  | decide +kernel

theorem ok_root_7_6_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r suffix3116 = some suffix3117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r ([3053737677487801014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3117
  | decide +kernel

theorem ok_root_7_6_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l suffix3117 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l ([0, 879, 587, 879, 587, 587, 587, 587, 587, 879, 587, 879, 587, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 575, 879, 879, 879, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_7_6_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r suffix3150 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r ([0, 587, 879, 575, 575, 587, 587, 575, 575, 587, 247, 575, 247, 587, 587, 575, 247, 435, 575, 575, 575, 879, 879, 575, 575, 575, 575, 575, 575, 587, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_7_6_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l suffix3183 = some suffix3216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l ([0, 987, 987, 987, 987, 587, 587, 987, 587, 987, 575, 987, 987, 587, 587, 987, 587, 987, 575, 987, 987, 879, 879, 987, 987, 987, 575, 987, 575, 879, 575, 987, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix3216
  | decide +kernel

theorem ok_root_7_6_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r suffix3216 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 247, 575, 575, 575, 247, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_7_6_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l suffix3249 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l ([3260613126430786518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_7_6_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r suffix3250 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r ([3832657828005102374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_6_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_7_6_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r suffix3252 = some suffix3253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r ([3652504660270335154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3253
  | decide +kernel

theorem ok_root_7_6_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l suffix3253 = some suffix3283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l ([0, 879, 435, 879, 879, 879, 879, 879, 879, 435, 435, 879, 435, 879, 435, 879, 879, 435, 435, 879, 435, 17, 879, 435, 435, 435, 435, 435, 879, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix3283
  | decide +kernel

theorem ok_root_7_6_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r suffix3283 = some suffix3316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r ([0, 435, 435, 4031220402391319562, 4346718314724271210, 435, 879, 879, 4608423664034772538, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix3316
  | decide +kernel

theorem ok_root_7_6_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l suffix3316 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l ([0, 987, 987, 987, 987, 987, 987, 987, 879, 879, 987, 987, 17, 987, 987, 987, 987] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_7_6_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r suffix3333 = some suffix3359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r ([0, 3995182706200134778, 4328703787365786850, 987, 4608414687586694826, 987, 4608405719728568090, 987, 575, 987, 575, 879, 575, 987, 575, 17, 4481702836120421882, 4608326666535425738, 435, 435, 987, 4013258419662832834, 435, 435, 987, 4571994335856379490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3359
  | decide +kernel

theorem ok_root_7_6_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l suffix3359 = some suffix3360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l ([2783231986794750630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3360
  | decide +kernel

theorem ok_root_7_6_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r suffix3360 = some suffix3361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r ([3422777974982934894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3361
  | decide +kernel

theorem ok_root_7_6_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l suffix3361 = some suffix3362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l ([2558051739096417314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3362
  | decide +kernel

theorem ok_root_7_6_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r suffix3362 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r ([3188555223440671542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_7_6_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l suffix3363 = some suffix3396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l ([0, 435, 435, 879, 435, 435, 435, 879, 435, 435, 435, 879, 435, 879, 435, 879, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix3396
  | decide +kernel

theorem ok_root_7_6_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r suffix3396 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root_7_6_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l suffix3429 = some suffix3459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l ([0, 987, 987, 987, 987, 879, 879, 987, 987, 987, 575, 987, 575, 879, 575, 987, 575, 435, 987, 987, 435, 987, 987, 987, 435, 987, 987, 435, 987, 987] ++ tail) = some tail from by
      intro tail
      rfl) suffix3459
  | decide +kernel

theorem ok_root_7_6_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r suffix3459 = some suffix3492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 575, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix3492
  | decide +kernel

theorem ok_root_7_6_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_10.r suffix2977 = some suffix3492 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.l T4_6.l T5_10.r suffix2978 = some suffix3492
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
            · exact ok_root_7_6_10_b1_b0
            · exact ok_root_7_6_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
            · exact ok_root_7_6_10_b1_b2
            · exact ok_root_7_6_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
            · exact ok_root_7_6_10_b1_b4
            · exact ok_root_7_6_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3080)
            · exact ok_root_7_6_10_b1_b6
            · exact ok_root_7_6_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3114)
            · exact ok_root_7_6_10_b1_b8
            · exact ok_root_7_6_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3116)
            · exact ok_root_7_6_10_b1_b10
            · exact ok_root_7_6_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
            · exact ok_root_7_6_10_b1_b12
            · exact ok_root_7_6_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
            · exact ok_root_7_6_10_b1_b14
            · exact ok_root_7_6_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3250)
            · exact ok_root_7_6_10_b1_b16
            · exact ok_root_7_6_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_7_6_10_b1_b18
            · exact ok_root_7_6_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_7_6_10_b1_b20
            · exact ok_root_7_6_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
            · exact ok_root_7_6_10_b1_b22
            · exact ok_root_7_6_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_7_6_10_b1_b24
            · exact ok_root_7_6_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
            · exact ok_root_7_6_10_b1_b26
            · exact ok_root_7_6_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3396)
            · exact ok_root_7_6_10_b1_b28
            · exact ok_root_7_6_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_7_6_10_b1_b30
            · exact ok_root_7_6_10_b1_b31

theorem ok_root_7_6_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_10.l suffix3492 = some suffix3495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_10.l ([0, 2107691613142026010, 734094431001761418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3495
  | decide +kernel

theorem ok_root_7_6_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_10.r suffix3495 = some suffix3614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_10.r ([0, 2855288807956366730, 3378066351818958242, 0, 987, 987, 987, 987, 987, 987, 987, 987, 2315242003972427662, 2161734929139549330, 2783521321888629850, 2504306614667347394, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 0, 987, 575, 987, 987, 987, 575, 987, 987, 575, 575, 987, 987, 575, 575, 987, 575, 575, 575, 987, 987, 575, 575, 987, 575, 575, 575, 987, 575, 575, 575, 575, 575, 896223030247888874, 2009279425843636330, 2873302665107089394, 3724851301312129186, 17, 2945360457007375586, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 0, 575, 575, 575, 575, 575, 987, 575, 575, 575, 575, 575, 575, 575, 575, 575, 987, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 2342123190667274538] ++ tail) = some tail from by
      intro tail
      rfl) suffix3614
  | decide +kernel

theorem ok_root_7_6_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_10.l suffix3614 = some suffix3847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_10.l ([0, 1112397653371168842, 0, 879, 879, 987, 879, 879, 879, 987, 879, 879, 879, 879, 879, 879, 879, 987, 879, 879, 879, 987, 879, 879, 879, 1006232197128081406, 879, 879, 879, 879, 879, 879, 879, 987, 879, 680051556853098954, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 1360755329739382782, 0, 1707743465846833150, 879, 1811664048233402366, 1334147406179102346, 879, 1131353082309005310, 1311791466062651390, 1273936022108949814, 1219936729736252750, 879, 2108694730539880446, 1590412779906686882, 879, 1491420887945555966, 879, 1345967159148383518, 1300975074620345654, 0, 1, 987, 987, 987, 6082083335542906, 0, 879, 587, 879, 587, 879, 587, 987, 587, 879, 587, 987, 587, 879, 587, 987, 587, 879, 879, 879, 879, 879, 879, 987, 879, 879, 879, 987, 879, 879, 879, 7515218371738058, 879, 6116804111153482, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 587, 987, 987, 879, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 233029240267631702, 0, 350417302126963650, 879, 314441204356738026, 879, 918028738172972190, 891051060744342710, 879, 587, 548575548292246482, 879, 512590671608867834, 879, 1035113455082163350, 1008135786243460270, 879, 879, 764862430507027534, 627270650630443006, 17, 0, 879, 879, 879, 879, 2517888775973568510, 879, 879, 987, 879, 879, 879, 17, 879, 879, 17, 879, 879, 879, 2440971610579222526, 0, 987, 987, 987, 987, 987, 0, 2581287101342568446, 1, 879, 2009378327224705022, 2513429989015904254, 2292920170837827582, 0, 1, 5888551451146730, 0, 879, 879, 987, 879, 879, 879, 7664669979671258, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 0, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 987, 1405822369135677254, 1279861158163251198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3847
  | decide +kernel

theorem ok_root_7_6_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix3848 = some suffix3881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l ([0, 879, 587, 879, 587, 879, 587, 879, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix3881
  | decide +kernel

theorem ok_root_7_6_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix3881 = some suffix3914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r ([0, 587, 879, 587, 879, 587, 879, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587, 879, 587, 879, 587, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix3914
  | decide +kernel

theorem ok_root_7_6_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix3914 = some suffix3947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l ([0, 987, 987, 987, 987, 987, 987, 987, 987, 587, 587, 987, 587, 587, 587, 987, 587, 987, 879, 987, 987, 987, 987, 987, 987, 879, 879, 987, 987, 879, 879, 987, 987] ++ tail) = some tail from by
      intro tail
      rfl) suffix3947
  | decide +kernel

theorem ok_root_7_6_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix3947 = some suffix3980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r ([0, 987, 4609496331348728178, 987, 987, 587, 4187055089531231294, 987, 4214146841299655854, 587, 587, 587, 587, 587, 587, 587, 587, 987, 4609408301707532674, 987, 987, 987, 4277162086020160670, 987, 4313252223787212046, 879, 879, 987, 987, 587, 587, 987, 987] ++ tail) = some tail from by
      intro tail
      rfl) suffix3980
  | decide +kernel

theorem ok_root_7_6_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix3980 = some suffix4008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l ([0, 879, 879, 2041615631010734078, 879, 587, 587, 587, 587, 879, 587, 1562324410107162118, 587, 879, 879, 879, 879, 2228988718395608806, 2706607395450806254, 2598556098580209662, 879, 879, 879, 879, 879, 879, 1598317988394372574, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix4008
  | decide +kernel

theorem ok_root_7_6_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix4008 = some suffix4009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r ([3192556626062089982] ++ tail) = some tail from by
      intro tail
      rfl) suffix4009
  | decide +kernel

theorem ok_root_7_6_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix4009 = some suffix4028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l ([0, 2499283431629529086, 3147801361685700606, 987, 587, 587, 987, 587, 1508325126324416022, 587, 1, 1, 3084724535590092798, 987, 879, 987, 987, 1, 1904755907734539958] ++ tail) = some tail from by
      intro tail
      rfl) suffix4028
  | decide +kernel

theorem ok_root_7_6_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix4028 = some suffix4049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r ([0, 3593534339335331702, 5, 587, 587, 587, 587, 587, 587, 587, 3584641334511738878, 3800594171731910406, 1, 587, 587, 987, 3246968162264432638, 2319280226721402782, 2769701440162807806, 1, 2706659764196892662] ++ tail) = some tail from by
      intro tail
      rfl) suffix4049
  | decide +kernel

theorem ok_root_7_6_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix4049 = some suffix4082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l ([0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 587, 879, 587, 879, 587, 587, 587, 879, 587, 587, 587, 587, 587, 587, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix4082
  | decide +kernel

theorem ok_root_7_6_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix4082 = some suffix4115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r ([0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 575, 587, 587, 587, 587, 587, 587, 587, 575, 587, 587, 587, 587, 587, 587, 575, 575, 587, 587, 587, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix4115
  | decide +kernel

theorem ok_root_7_6_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix4115 = some suffix4148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l ([0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 587, 987, 987, 879, 587, 987, 587, 879, 587, 987, 587, 587, 587, 987, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix4148
  | decide +kernel

theorem ok_root_7_6_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix4148 = some suffix4181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r ([0, 587, 575, 587, 575, 587, 587, 587, 587, 575, 575, 575, 575, 587, 587, 587, 575, 575, 575, 575, 575, 587, 587, 587, 575, 575, 575, 575, 575, 587, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix4181
  | decide +kernel

theorem ok_root_7_6_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix4181 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l ([0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 879, 587, 879, 587, 879, 879, 879, 587, 879, 587, 587, 587, 879, 587, 879, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
