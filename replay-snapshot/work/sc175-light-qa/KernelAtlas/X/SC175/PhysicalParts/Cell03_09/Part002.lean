import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_09.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.r T4_1.l T5_2.l suffix2074 = some suffix2079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.r T4_1.l T5_2.l ([0, 205910963327596050, 421266023283422078, 5, 24676431522952442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2079
  | decide +kernel

theorem ok_root_8_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.r T4_1.l T5_2.r suffix2079 = some suffix2080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.r T4_1.l T5_2.r ([1172619442723360774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2080
  | decide +kernel

theorem ok_root_8_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.r T4_1.r T5_2.l suffix2080 = some suffix2118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_8.r T4_1.r T5_2.l ([0, 1822473407350894598, 2127918133354573830, 2894487684203638790, 1, 5, 1614217367695257606, 2579199817733074950, 2650457908205293574, 1143331787997442982, 1363027887606722574, 2625595405344755998, 2705328304771149830, 629437354028823906, 0, 5, 825921002570510766, 1280177738279104518, 5, 1005295467765952590, 1103, 1103, 61171369404003682, 492681426102121094, 1103, 1103, 1103, 1103, 6996352814675410, 240541565490033478, 5, 87322395441886182, 1949922820356043382, 2236918269921062918, 1, 565618117955285622, 1336950632690479630, 1642364675615879174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2118
  | decide +kernel

theorem ok_root_8_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.r T4_1.r T5_2.r suffix2118 = some suffix2130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_8.r T4_1.r T5_2.r ([0, 2028082675737579526, 1, 1929566768195792902, 1, 2758571477386952710, 1307744607454171142, 1901753660182155270, 2560443489036271622, 2649834339196264454, 907241097283964934, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2130
  | decide +kernel

theorem ok_root_8_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_8.v).add T4_1.v).add T5_2.v) T1_3 T2_9 T3_8 T4_1 T5_2 suffix401 = some suffix2130 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_9 T3_8 T4_1 T5_2 suffix402 = some suffix2130
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix413)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_8_1_2_b0
            · exact ok_root_8_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_1_2_b2
            · exact ok_root_8_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix411)
            · exact ok_root_8_1_2_b4
            · exact ok_root_8_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix412)
            · exact ok_root_8_1_2_b6
            · exact ok_root_8_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_8_1_2_b8
            · exact ok_root_8_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
            · exact ok_root_8_1_2_b10
            · exact ok_root_8_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_8_1_2_b12
            · exact ok_root_8_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
            · exact ok_root_8_1_2_b14
            · exact ok_root_8_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_8_1_2_b16
            · exact ok_root_8_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_8_1_2_b18
            · exact ok_root_8_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_8_1_2_b20
            · exact ok_root_8_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
            · exact ok_root_8_1_2_b22
            · exact ok_root_8_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_8_1_2_b24
            · exact ok_root_8_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
            · exact ok_root_8_1_2_b26
            · exact ok_root_8_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_8_1_2_b28
            · exact ok_root_8_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
            · exact ok_root_8_1_2_b30
            · exact ok_root_8_1_2_b31

theorem ok_root_8_1_3 : run_root_8_1 T5_3 suffix2130 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_3 ([0, 3415613744714235910, 2810253850003973226, 3500262937915129862, 2713280781037993990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix2135 = some suffix2136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_10 ([8045910809216962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2136
  | decide +kernel

theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix2136 = some suffix2137 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_11 ([387305519858620338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2137
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix333 = some suffix2137 := by
  have h12 : allH [] run_root_8_1 suffix2137 = some suffix2137 := rfl
  have h11 := prepend (f := run_root_8_1) ok_root_8_1_11 h12
  have h10 := prepend (f := run_root_8_1) ok_root_8_1_10 h11
  have h9 := prepend (f := run_root_8_1) ok_root_8_1_9 h10
  have h8 := prepend (f := run_root_8_1) ok_root_8_1_8 h9
  have h7 := prepend (f := run_root_8_1) ok_root_8_1_7 h8
  have h6 := prepend (f := run_root_8_1) ok_root_8_1_6 h7
  have h5 := prepend (f := run_root_8_1) ok_root_8_1_5 h6
  have h4 := prepend (f := run_root_8_1) ok_root_8_1_4 h5
  have h3 := prepend (f := run_root_8_1) ok_root_8_1_3 h4
  have h2 := prepend (f := run_root_8_1) ok_root_8_1_2 h3
  have h1 := prepend (f := run_root_8_1) ok_root_8_1_1 h2
  have h0 := prepend (f := run_root_8_1) ok_root_8_1_0 h1
  exact h0

theorem ok_root_8_2 : run_root_8 T4_2 suffix2137 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([2480458655769688186, 0, 3972170529924645726, 3056884223994193706, 3485782865167585358, 2859561468758037390, 0, 3944349669930713094, 3493159413359894534, 0, 3935182908613650146, 4502359385386206306, 3943596372319217218, 4069424483778715790, 3998699496084194362, 4592822941479108614, 3475762970198509074, 3925854652752642878, 0, 4609742768239411718, 4609636562565038942, 4608924929853161822, 4015329821203611654, 1, 4213408297419661318, 3834473593612337158, 3164928666055090182, 1, 0, 3819048409699737734, 3511639111346192390, 3264595164855657238, 3444141566093778950, 2714352632825180166, 0, 1, 3254151304375246854, 1, 0, 3474485377188798470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix2177 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix2177 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix2177 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix2177 = some suffix2178 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([3335434499884480106] ++ tail) = some tail from by
      intro tail
      rfl) suffix2178
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix2178 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2181 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix2181 = some suffix2182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2182
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix2182 = some suffix2184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2184
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix2184 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([31533279753965502, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix325 = some suffix2186 := by
  have h12 : allH [] run_root_8 suffix2186 = some suffix2186 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_9.v).add T3_9.v).add v.v) T1_3 T2_9 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix2186 = some suffix2188 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2188
  | decide +kernel

noncomputable def run_root_9_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_9.v).add T4_1.v).add v.v) T1_3 T2_9 T3_9 T4_1 v

theorem ok_root_9_1_0 : run_root_9_1 T5_0 suffix2188 = some suffix2188 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2188
  | decide +kernel

theorem ok_root_9_1_1 : run_root_9_1 T5_1 suffix2188 = some suffix2192 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_1 ([0, 917283155092699842, 2299923245038598394, 1080261384442206018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2192
  | decide +kernel

theorem ok_root_9_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.l T4_1.l T5_2.l suffix2193 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.l T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_9_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.l T4_1.l T5_2.r suffix2193 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.l T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_9_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.l T4_1.r T5_2.l suffix2193 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.l T4_1.r T5_2.l ([2767330037059597834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_9_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.l T4_1.r T5_2.r suffix2194 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.l T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_9_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.r T4_1.l T5_2.l suffix2194 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_9_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.r T4_1.l T5_2.r suffix2194 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_9_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.r T4_1.r T5_2.l suffix2194 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.l T3_9.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_9_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.r T4_1.r T5_2.r suffix2194 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.l T3_9.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_9_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.l T4_1.l T5_2.l suffix2194 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.l T4_1.l T5_2.l ([0, 1388569548587792218, 1729388265435247834, 5065465491413338, 1303110972281453822, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 473226801833835082, 5, 7065575062591722, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 5869616764860442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_9_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.l T4_1.l T5_2.r suffix2239 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.l T4_1.l T5_2.r ([0, 2242799421533312146, 1067360901611591538, 0, 1103, 1103, 1583, 1103, 1103, 1103, 1103, 1103, 1103, 1583, 1103, 1583, 1103, 1103, 2089677738736693790, 1103, 1103, 1103, 1103, 1103, 1103, 1583, 1103, 1103, 2278828682181780850, 1585273815690180546, 17, 4863825719113298, 419176884295693394, 1378109388043449222, 103652029917820434, 1233993980907369810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.l T4_1.r T5_2.l suffix2275 = some suffix2404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.l T4_1.r T5_2.l ([0, 2731424385334216450, 3144572520652633114, 3528368005788927314, 0, 1103, 1103, 1103, 1103, 1103, 635, 1103, 0, 1103, 1103, 1103, 1103, 1103, 13, 635, 635, 635, 635, 1103, 1103, 1103, 635, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 635, 635, 635, 1103, 1103, 635, 635, 13, 0, 13, 635, 635, 13, 635, 13, 13, 635, 635, 635, 635, 2388596660183673082, 13, 1668636832566342818, 1928790866504184286, 13, 3217584447565337006, 899524204200720402, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 635, 635, 1103, 1103, 1103, 635, 1103, 1103, 1103, 1103, 5, 1288493878134960302, 1103, 1103, 1103, 635, 1103, 1103, 1103, 1103, 2552318338444126042, 0, 3861502437297087286, 3662737948134490646, 13, 4410757002957783734, 13, 3509562706936390374, 13, 635, 635, 635, 635, 635, 635, 635, 2883922904057499758, 2865412363810558070, 13, 3825131280071500094, 2631598188212351438, 2694213936599871854, 3662948831028740630, 635, 635, 635, 635, 1795080283402195958, 635, 13, 635, 574798555345058106, 771858141036934914, 13, 2470409121173563034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2404
  | decide +kernel

theorem ok_root_9_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.l T4_1.r T5_2.r suffix2404 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.l T4_1.r T5_2.r ([0, 3152938906491437862, 3878831144504345318, 0, 1103, 3260876494110786286, 3932536343285859294, 3743139345073136462, 3234004000431236102, 3206798036900856702, 3851445067224876146, 3689069675366302678, 1103, 1103, 635, 3968433435132511238, 1103, 1583, 1103, 3887350955164550290, 1103, 2711279508113883574, 1103, 3297142682562200094, 1103, 2648193860239139414, 3279294945963696942, 3234057026097529526, 635, 1103, 635, 635, 1103, 1103, 635, 3279163262266270518, 3161533462459368366, 0, 4446337542829638730, 4166829068435219366, 13, 13, 635, 635, 635, 635, 635, 4410176941854139650, 635, 4608766007405823394, 3995824120911545094, 3797411135940993662, 4491575771933500278, 4221070090157359838, 3914732836260627366, 3734334258389484310, 13, 4167009190773744494, 635, 635, 635, 635, 635, 635, 635, 635, 3905497277889717070, 1792494250113985326, 2864295637894522274, 3536900216389281474, 3626194631212975410, 2306298065293299806, 3297902604011499542, 0, 1103, 2071663331838808230, 1103, 2774593648248824046, 1103, 1990598469784703342, 2585547690598162902, 2684468819013763470, 1103, 1103, 635, 635, 1103, 1103, 635, 1103, 1103, 1414138254252003334, 1918954060207624198, 2189055791736295430, 5, 1765699697205923974, 2071839039009665134, 1103, 1103, 635, 1103, 1103, 1103, 1103, 1576346597853909030, 2224803062306107550, 0, 3473257524476920238, 3378453637610496350, 4077113111497097774, 3860681329970553278, 3369639462775997022, 3297353574046417398, 3987014619001504470, 3797604443829101142, 635, 635, 635, 635, 635, 635, 635, 635, 2874138560534823006, 2900966936310243390, 3608624843423342830, 3482282582205677734, 2747984917100945694, 2801834907820450014, 3500494386002035110, 3396678919014236478, 635, 635, 635, 635, 635, 635, 635, 635, 3261527121526980654, 1239313289322690534, 1909533204070789982, 2784667463977096118, 2928146082064753326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_9_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.r T4_1.l T5_2.l suffix2548 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_9_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.r T4_1.l T5_2.r suffix2548 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.r T4_1.l T5_2.r ([1148424608600365674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_9_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.r T4_1.r T5_2.l suffix2549 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_9.r T3_9.r T4_1.r T5_2.l ([1929845224254765458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

theorem ok_root_9_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.r T4_1.r T5_2.r suffix2550 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_9.r T3_9.r T4_1.r T5_2.r ([1964347900313311538] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.l T4_1.l T5_2.l suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.l T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.l T4_1.l T5_2.r suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.l T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.l T4_1.r T5_2.l suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.l T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.l T4_1.r T5_2.r suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.l T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.r T4_1.l T5_2.l suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.r T4_1.l T5_2.r suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.r T4_1.r T5_2.l suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.l T3_9.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.r T4_1.r T5_2.r suffix2551 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.l.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.l T3_9.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_9_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.l T4_1.l T5_2.l suffix2551 = some suffix2553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.l T4_1.l T5_2.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2553
  | decide +kernel

theorem ok_root_9_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.l T4_1.l T5_2.r suffix2553 = some suffix2554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.l T4_1.l T5_2.r ([5505249296954634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2554
  | decide +kernel

theorem ok_root_9_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.l T4_1.r T5_2.l suffix2554 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.l T4_1.r T5_2.l ([0, 5, 2334994248769433606, 232737708286408394, 457152928432518274, 1408901175398364394, 1642213858544185758, 114624055658673682, 1052619662950307514, 1191510539298141234, 5, 800582206681510978, 1016144159133659574, 583534489070728166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_9_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.l T4_1.r T5_2.r suffix2568 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.l T4_1.r T5_2.r ([0, 2523627292550508550, 789540216279921102, 1360798466623385606, 2073583971814903814, 2406323162891505670, 420033726043386846, 824430263676170598, 1505795686749171982, 2018525189015875590, 438655518278414862, 1443309314700447750, 1902245760355045382, 862124863148519798, 1352472328897540102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_9_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.r T4_1.l T5_2.l suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_9_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.r T4_1.l T5_2.r suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.r T4_1.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_9_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.r T4_1.r T5_2.l suffix2583 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_9.r T3_9.r T4_1.r T5_2.l ([115466552706332666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

theorem ok_root_9_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.r T4_1.r T5_2.r suffix2584 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_9.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_9.r T3_9.r T4_1.r T5_2.r ([285425663421183394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_9_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_9.v).add T4_1.v).add T5_2.v) T1_3 T2_9 T3_9 T4_1 T5_2 suffix2192 = some suffix2585 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_9 T3_9 T4_1 T5_2 suffix2193 = some suffix2585
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_9_1_2_b0
            · exact ok_root_9_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_9_1_2_b2
            · exact ok_root_9_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_9_1_2_b4
            · exact ok_root_9_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_9_1_2_b6
            · exact ok_root_9_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_9_1_2_b8
            · exact ok_root_9_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_9_1_2_b10
            · exact ok_root_9_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
            · exact ok_root_9_1_2_b12
            · exact ok_root_9_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2550)
            · exact ok_root_9_1_2_b14
            · exact ok_root_9_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b16
            · exact ok_root_9_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b18
            · exact ok_root_9_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b20
            · exact ok_root_9_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_9_1_2_b22
            · exact ok_root_9_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_9_1_2_b24
            · exact ok_root_9_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2568)
            · exact ok_root_9_1_2_b26
            · exact ok_root_9_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_9_1_2_b28
            · exact ok_root_9_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_9_1_2_b30
            · exact ok_root_9_1_2_b31

theorem ok_root_9_1_3 : run_root_9_1 T5_3 suffix2585 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_3 ([0, 2296843200392365962, 3107490592979485566, 2467978947559294898, 2217102021921722374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_4 : run_root_9_1 T5_4 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_5 : run_root_9_1 T5_5 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_6 : run_root_9_1 T5_6 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_7 : run_root_9_1 T5_7 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_8 : run_root_9_1 T5_8 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_9 : run_root_9_1 T5_9 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_10 : run_root_9_1 T5_10 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1_11 : run_root_9_1 T5_11 suffix2590 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix2188 = some suffix2590 := by
  have h12 : allH [] run_root_9_1 suffix2590 = some suffix2590 := rfl
  have h11 := prepend (f := run_root_9_1) ok_root_9_1_11 h12
  have h10 := prepend (f := run_root_9_1) ok_root_9_1_10 h11
  have h9 := prepend (f := run_root_9_1) ok_root_9_1_9 h10
  have h8 := prepend (f := run_root_9_1) ok_root_9_1_8 h9
  have h7 := prepend (f := run_root_9_1) ok_root_9_1_7 h8
  have h6 := prepend (f := run_root_9_1) ok_root_9_1_6 h7
  have h5 := prepend (f := run_root_9_1) ok_root_9_1_5 h6
  have h4 := prepend (f := run_root_9_1) ok_root_9_1_4 h5
  have h3 := prepend (f := run_root_9_1) ok_root_9_1_3 h4
  have h2 := prepend (f := run_root_9_1) ok_root_9_1_2 h3
  have h1 := prepend (f := run_root_9_1) ok_root_9_1_1 h2
  have h0 := prepend (f := run_root_9_1) ok_root_9_1_0 h1
  exact h0

theorem ok_root_9_2 : run_root_9 T4_2 suffix2590 = some suffix2628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 2336290691722852138, 0, 0, 13, 3434636837986256250, 13, 0, 4033043842920555946, 4473693289049539382, 13, 3988069419650916886, 4023369060441055262, 3474509528364827850, 3726025562551247486, 13, 2758516351963809770, 0, 2786668246956066138, 3083655134391054854, 2650966522598483114, 2318079223756533766, 1732505015223841070, 0, 3190994742752952326, 3127408615240622086, 3961505364618641414, 3010691543841632390, 3046070628188577798, 2488486754411188230, 2083039136326414342, 2343764859682967558, 2011569724398262122, 2056333042514171010, 0, 3906170187512258566, 2821577617254776838, 2460796006094393374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2628
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix2628 = some suffix2629 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([4124127386483958234] ++ tail) = some tail from by
      intro tail
      rfl) suffix2629
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix2629 = some suffix2629 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2629
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix2629 = some suffix2629 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2629
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix2629 = some suffix2636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 3726772679671460382, 3434303716020092934, 3362113050783819298, 3700208478404481654, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2636
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix2636 = some suffix2747 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([0, 3591532748670506650, 0, 3942919073116254806, 4041628828709565466, 3618633511490082098, 3744813465910547462, 3699443217900623426, 3834595187136648538, 3735762286157083786, 0, 4159232635718586374, 4311923971122123326, 4501207320096436230, 3916064600976855638, 4123388599426600966, 4032815143308399634, 4339156674884055574, 1, 3925019023631454958, 4213425321660633166, 0, 3969360128019658418, 0, 4221570503027553730, 4608888883919115322, 5, 4375176675700937318, 3398045090284758954, 3591831815430755962, 3452035508969969738, 3735920614615357346, 0, 3690620736381228674, 13, 3582745451858810170, 3564458374306232050, 3672588745769612866, 13, 13, 13, 3537586309989168890, 3591708670631630218, 13, 0, 3807749510981178850, 3717950197686514694, 3925256518025703982, 3834771108812567890, 4069046250232042478, 3564871790703465794, 3727124522549310446, 3672747075259487818, 3861977424287028554, 3682106118872584934, 3735911819621053514, 3952225339206595182, 3591849408002569570, 3763118135187796990, 0, 3645285672894461906, 3789409656920864602, 5, 13, 3627447196052502506, 3762282505629399322, 3645540759709521562, 3510538323937482554, 3564379209049716826, 0, 3987585632493287098, 4302855198268388794, 4248354605625989242, 4581585930518788106, 3807608773107029882, 4068861531632703186, 4014448899970857226, 4410721686056204522, 3816739118083462562, 4087043056479982634, 5, 4347873602112878130, 3654715084538787466, 3879983026644784498, 3762563980656433146, 4077851138491758418, 3353396913032613894, 3556031854580592822, 3173032235052738194, 3466082870222877454, 0, 0, 3708837445248324842, 3970195757158675190, 3564792625832678874, 3763082950756971610, 3573632698976188210, 3852961428696053266, 0, 3317246211193233414, 3961085231976280070, 3979757925646626822, 4060647070183003226, 3011362247675113478, 3218658982334767110, 3701049396666716166, 0, 0, 3379617275940161274, 13, 3046544417166854490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2747
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix2747 = some suffix2756 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 3253446116396907154, 3627491724231531162, 3011289674409785754, 0, 9, 2813300447579944746, 2822142166039127066, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2756
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix2756 = some suffix2756 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2756
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix2756 = some suffix2757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2757
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix2757 = some suffix2758 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([4678575456137110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2758
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2186 = some suffix2758 := by
  have h12 : allH [] run_root_9 suffix2758 = some suffix2758 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_9.v).add T3_10.v).add v.v) T1_3 T2_9 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix2758 = some suffix2758 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2758
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix2758 = some suffix2759 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2759
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix2759 = some suffix2762 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([13, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2762
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix2762 = some suffix2764 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2764
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix2764 = some suffix2765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([3763214893999200170] ++ tail) = some tail from by
      intro tail
      rfl) suffix2765
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix2765 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0, 3200993491031167142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
