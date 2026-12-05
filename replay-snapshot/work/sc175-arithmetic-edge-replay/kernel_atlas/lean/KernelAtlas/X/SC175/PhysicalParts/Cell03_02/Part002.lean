import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_02.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_5.l suffix1959 = some suffix2234 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.r T4_4.l T5_5.l suffix1960 = some suffix2234
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_7_4_5_b4_b0
            · exact ok_root_7_4_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
            · exact ok_root_7_4_5_b4_b2
            · exact ok_root_7_4_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2029)
            · exact ok_root_7_4_5_b4_b4
            · exact ok_root_7_4_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
            · exact ok_root_7_4_5_b4_b6
            · exact ok_root_7_4_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_7_4_5_b4_b8
            · exact ok_root_7_4_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_7_4_5_b4_b10
            · exact ok_root_7_4_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2157)
            · exact ok_root_7_4_5_b4_b12
            · exact ok_root_7_4_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_7_4_5_b4_b14
            · exact ok_root_7_4_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_7_4_5_b4_b16
            · exact ok_root_7_4_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_7_4_5_b4_b18
            · exact ok_root_7_4_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_7_4_5_b4_b20
            · exact ok_root_7_4_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_7_4_5_b4_b22
            · exact ok_root_7_4_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
            · exact ok_root_7_4_5_b4_b24
            · exact ok_root_7_4_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
            · exact ok_root_7_4_5_b4_b26
            · exact ok_root_7_4_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
            · exact ok_root_7_4_5_b4_b28
            · exact ok_root_7_4_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
            · exact ok_root_7_4_5_b4_b30
            · exact ok_root_7_4_5_b4_b31

theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_5.r suffix2234 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_5.r ([0, 700604409822664258, 664566816811852834, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 729063465541111814, 998918528148275206, 0, 47, 47, 47, 47, 1418262620956401670, 1472217803922915334, 863, 47, 47, 47, 47, 47, 1301256957273972742, 47, 47, 47, 47, 47, 47, 47, 1044684098042064902, 1427261006955028486, 1472217795349741574, 47, 47, 47, 47, 882660056058540038, 972608825868619782, 47, 47, 1597703244499173382, 7146730047747986, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 116732134450475286, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 343, 47, 47, 47, 47, 47, 47, 47, 756603221212647486, 47, 47, 47, 47, 47, 47, 47, 666531202861912222, 47, 47, 1143050719916269574, 250640271296477058, 511910622150915522, 502833054227989462, 684212118367244294, 945042449696661510, 7559888499636018, 7480758072960370, 8865576915841286, 161759222702579718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_7_4_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l suffix2421 = some suffix2454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l ([0, 543, 47, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2454
  | decide +kernel

theorem ok_root_7_4_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r suffix2454 = some suffix2487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2487
  | decide +kernel

theorem ok_root_7_4_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l suffix2487 = some suffix2520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 3889632341428003254, 543, 543, 543, 543, 543, 543, 543, 3709417987580576446, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2520
  | decide +kernel

theorem ok_root_7_4_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r suffix2520 = some suffix2553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r ([0, 543, 47, 543, 543, 543, 47, 543, 543, 47, 47, 543, 47, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2553
  | decide +kernel

theorem ok_root_7_4_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l suffix2553 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l ([0, 863, 863, 863, 543, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 543, 543, 543, 863, 863, 863, 543, 863, 543, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

theorem ok_root_7_4_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r suffix2584 = some suffix2617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r ([0, 543, 47, 543, 47, 863, 863, 863, 863, 47, 47, 543, 47, 863, 47, 863, 863, 543, 47, 543, 47, 863, 863, 863, 863, 543, 47, 543, 47, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2617
  | decide +kernel

theorem ok_root_7_4_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l suffix2617 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 543, 543, 863, 863, 543, 2741923390454628358, 543, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_7_4_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r suffix2640 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r ([0, 543, 543, 863, 863, 863, 863, 863, 863, 543, 47, 863, 863, 863, 863, 863, 863, 543, 543, 543, 543, 863, 863, 863, 863, 543, 47, 543, 543, 863, 543, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_7_4_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l suffix2673 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l ([0, 543, 47, 543, 543, 863, 543, 863, 543, 995, 995, 995, 995, 1115, 863, 995, 863, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 995, 995, 995, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_7_4_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r suffix2706 = some suffix2739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2739
  | decide +kernel

theorem ok_root_7_4_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l suffix2739 = some suffix2772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l ([0, 543, 543, 995, 543, 863, 543, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 995, 543, 995, 543, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix2772
  | decide +kernel

theorem ok_root_7_4_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r suffix2772 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r ([0, 47, 47, 543, 47, 47, 47, 543, 47, 47, 47, 995, 47, 863, 47, 995, 47, 47, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_7_4_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l suffix2805 = some suffix2838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 543, 863, 863, 863, 863, 1115, 1115, 1115, 863, 1231, 863, 1231, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2838
  | decide +kernel

theorem ok_root_7_4_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r suffix2838 = some suffix2871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 863, 47, 863, 47, 47, 47, 863, 47, 863, 47, 863, 47, 47, 47, 543, 47, 863, 47, 863, 47, 863, 47, 863, 47, 863, 47, 863, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix2871
  | decide +kernel

theorem ok_root_7_4_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l suffix2871 = some suffix2904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l ([0, 863, 863, 3192168213599903750, 863, 863, 863, 863, 863, 1115, 863, 1231, 995, 863, 863, 2804955806513405958, 863, 1231, 543, 1231, 995, 863, 863, 1231, 863, 995, 995, 995, 995, 1231, 863, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix2904
  | decide +kernel

theorem ok_root_7_4_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r suffix2904 = some suffix2937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r ([0, 863, 47, 863, 863, 863, 863, 863, 863, 863, 47, 863, 863, 863, 863, 863, 863, 543, 47, 543, 543, 863, 863, 863, 863, 543, 47, 995, 543, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2937
  | decide +kernel

theorem ok_root_7_4_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l suffix2937 = some suffix2965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2965
  | decide +kernel

theorem ok_root_7_4_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r suffix2965 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r ([0, 543, 47, 543, 47, 543, 47, 543, 47, 47, 47, 543, 47, 543, 47, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_7_4_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l suffix2998 = some suffix3022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3022
  | decide +kernel

theorem ok_root_7_4_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r suffix3022 = some suffix3055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3055
  | decide +kernel

theorem ok_root_7_4_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l suffix3055 = some suffix3056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l ([1283524377253859686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3056
  | decide +kernel

theorem ok_root_7_4_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r suffix3056 = some suffix3085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r ([0, 543, 543, 543, 543, 1292337839409483782, 1355291434102501382, 543, 543, 543, 47, 543, 47, 863, 1229269783679021062, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3085
  | decide +kernel

theorem ok_root_7_4_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l suffix3085 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l ([0, 543, 543, 543, 543, 543, 1231, 17, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_7_4_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r suffix3095 = some suffix3124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3124
  | decide +kernel

theorem ok_root_7_4_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l suffix3124 = some suffix3157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 543, 543, 995, 543, 995, 543, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 543, 543, 1231, 543, 995, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3157
  | decide +kernel

theorem ok_root_7_4_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r suffix3157 = some suffix3190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3190
  | decide +kernel

theorem ok_root_7_4_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l suffix3190 = some suffix3223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 995, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 995, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3223
  | decide +kernel

theorem ok_root_7_4_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r suffix3223 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r ([0, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_7_4_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l suffix3256 = some suffix3280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l ([0, 1231, 543, 1231, 543, 1231, 1231, 1231, 1231, 1231, 1231, 995, 1231, 1231, 1231, 1231, 543, 1231, 543, 1231, 1231, 1231, 543, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix3280
  | decide +kernel

theorem ok_root_7_4_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r suffix3280 = some suffix3313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r ([0, 543, 47, 543, 47, 1231, 1089754926559465478, 543, 543, 1231, 47, 543, 47, 1231, 945736469812531206, 1231, 1382338973477953542, 543, 543, 543, 543, 702498538990833958, 684519324853539006, 543, 543, 543, 543, 543, 543, 1231, 567443309548114190, 1231, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3313
  | decide +kernel

theorem ok_root_7_4_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l suffix3313 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l ([0, 1231, 543, 995, 543, 1231, 1231, 995, 543, 995, 995, 1231, 1231, 1231, 543, 543, 995, 543, 543, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_7_4_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r suffix3333 = some suffix3366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r ([0, 543, 47, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 1231, 543, 2102571153038860294, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix3366
  | decide +kernel

theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_5.l suffix2420 = some suffix3366 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.r T4_4.r T5_5.l suffix2421 = some suffix3366
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_7_4_5_b6_b0
            · exact ok_root_7_4_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
            · exact ok_root_7_4_5_b6_b2
            · exact ok_root_7_4_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_7_4_5_b6_b4
            · exact ok_root_7_4_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_7_4_5_b6_b6
            · exact ok_root_7_4_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
            · exact ok_root_7_4_5_b6_b8
            · exact ok_root_7_4_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
            · exact ok_root_7_4_5_b6_b10
            · exact ok_root_7_4_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_7_4_5_b6_b12
            · exact ok_root_7_4_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2904)
            · exact ok_root_7_4_5_b6_b14
            · exact ok_root_7_4_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
            · exact ok_root_7_4_5_b6_b16
            · exact ok_root_7_4_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
            · exact ok_root_7_4_5_b6_b18
            · exact ok_root_7_4_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
            · exact ok_root_7_4_5_b6_b20
            · exact ok_root_7_4_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
            · exact ok_root_7_4_5_b6_b22
            · exact ok_root_7_4_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_7_4_5_b6_b24
            · exact ok_root_7_4_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
            · exact ok_root_7_4_5_b6_b26
            · exact ok_root_7_4_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
            · exact ok_root_7_4_5_b6_b28
            · exact ok_root_7_4_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
            · exact ok_root_7_4_5_b6_b30
            · exact ok_root_7_4_5_b6_b31

theorem ok_root_7_4_5_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l suffix3367 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r suffix3400 = some suffix3433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3433
  | decide +kernel

theorem ok_root_7_4_5_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l suffix3433 = some suffix3466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 543, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3466
  | decide +kernel

theorem ok_root_7_4_5_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r suffix3466 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 1, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_7_4_5_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l suffix3493 = some suffix3526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 863, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 863, 47, 863, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3526
  | decide +kernel

theorem ok_root_7_4_5_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r suffix3526 = some suffix3527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r ([2011906480099409926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3527
  | decide +kernel

theorem ok_root_7_4_5_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l suffix3527 = some suffix3559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l ([0, 47, 47, 1, 1, 863, 1, 863, 47, 47, 47, 47, 47, 47, 863, 1, 47, 47, 543, 1, 863, 1, 1, 1, 47, 47, 47, 47, 47, 47, 863, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3559
  | decide +kernel

theorem ok_root_7_4_5_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r suffix3559 = some suffix3560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r ([2345075794686345222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3560
  | decide +kernel

theorem ok_root_7_4_5_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l suffix3560 = some suffix3593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3593
  | decide +kernel

theorem ok_root_7_4_5_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r suffix3593 = some suffix3625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3625
  | decide +kernel

theorem ok_root_7_4_5_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l suffix3625 = some suffix3658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3658
  | decide +kernel

theorem ok_root_7_4_5_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.r suffix3658 = some suffix3689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3689
  | decide +kernel

theorem ok_root_7_4_5_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.l suffix3689 = some suffix3722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3722
  | decide +kernel

theorem ok_root_7_4_5_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.r suffix3722 = some suffix3755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3755
  | decide +kernel

theorem ok_root_7_4_5_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.l suffix3755 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 863, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_4_5_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.r suffix3788 = some suffix3820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3820
  | decide +kernel

theorem ok_root_7_4_5_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l suffix3820 = some suffix3853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 47, 543, 47, 543, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3853
  | decide +kernel

theorem ok_root_7_4_5_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r suffix3853 = some suffix3883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 13, 47, 47, 13, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3883
  | decide +kernel

theorem ok_root_7_4_5_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l suffix3883 = some suffix3916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l ([0, 47, 47, 543, 543, 47, 47, 543, 543, 47, 47, 47, 47, 47, 47, 47, 47, 543, 543, 543, 543, 543, 543, 543, 543, 47, 47, 543, 543, 47, 47, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3916
  | decide +kernel

theorem ok_root_7_4_5_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r suffix3916 = some suffix3949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r ([0, 47, 47, 543, 2515510124599836678, 47, 47, 543, 1, 47, 47, 47, 47, 47, 47, 47, 47, 543, 988931542134293874, 543, 1443698347115226062, 543, 1089096202291929094, 543, 1, 47, 47, 47, 1200407210205603066, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3949
  | decide +kernel

theorem ok_root_7_4_5_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l suffix3949 = some suffix3982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l ([0, 47, 47, 47, 47, 1409246634240483334, 1463210630479872006, 543, 1, 47, 47, 47, 47, 47, 47, 47, 47, 543, 543, 543, 543, 1008655344006279174, 1089614515345969158, 543, 1, 47, 47, 47, 47, 819609721455161350, 900568909974712326, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix3982
  | decide +kernel

theorem ok_root_7_4_5_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r suffix3982 = some suffix3983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r ([1543765662115864582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3983
  | decide +kernel

theorem ok_root_7_4_5_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l suffix3983 = some suffix4016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l ([0, 543, 47, 543, 543, 543, 1, 543, 1, 47, 47, 543, 47, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix4016
  | decide +kernel

theorem ok_root_7_4_5_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r suffix4016 = some suffix4042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r ([0, 47, 47, 1, 1, 47, 47, 47, 47, 47, 47, 47, 543, 1, 543, 1, 1, 1, 47, 47, 47, 47, 47, 47, 543, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4042
  | decide +kernel

theorem ok_root_7_4_5_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l suffix4042 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_7_4_5_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r suffix4075 = some suffix4105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix4105
  | decide +kernel

theorem ok_root_7_4_5_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l suffix4105 = some suffix4138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix4138
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_02
