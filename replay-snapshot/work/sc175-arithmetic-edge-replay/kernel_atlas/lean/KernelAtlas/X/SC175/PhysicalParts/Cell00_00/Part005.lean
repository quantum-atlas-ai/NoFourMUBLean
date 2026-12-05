import KernelAtlas.X.SC175.PhysicalParts.Cell00_00.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_9.r T4_4.l T5_9.l suffix4190 = some suffix4245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_9.r T4_4.l T5_9.l ([0, 2422945366365039926, 2756211515301620650, 1172514179050679654, 0, 1243, 1243, 1243, 1243, 227, 1243, 1243, 1243, 1243, 227, 227, 1243, 1243, 1243, 7198451723447846, 0, 1243, 1243, 1243, 2216606538136251106, 1243, 1243, 1243, 1243, 227, 783, 783, 783, 1243, 1243, 1243, 1243, 227, 1243, 227, 1243, 1243, 1243, 1243, 1243, 7242362865794510, 2224786631667306046, 132630957828952062, 950266545982131586, 123553294775234558, 1113400654378601838, 1712550404638939810, 331642187600501730, 1927549346823081182, 7048917647883686] ++ tail) = some tail from by
      intro tail
      rfl) suffix4245
  | decide +kernel

theorem ok_root_9_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_0.r T3_9.r T4_4.l T5_9.r suffix4245 = some suffix4249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_0.r T2_0.r T3_9.r T4_4.l T5_9.r ([0, 21, 7905824356592726, 7672728218348838] ++ tail) = some tail from by
      intro tail
      rfl) suffix4249
  | decide +kernel

theorem ok_root_9_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_0.r T3_9.r T4_4.r T5_9.l suffix4249 = some suffix4288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_0.r T2_0.r T3_9.r T4_4.r T5_9.l ([0, 17, 1685783592924355586, 1783803388093001358, 0, 5, 2513879117526473018, 5, 17, 17, 5, 783, 783, 783, 783, 1243, 375, 5, 5, 5, 5, 5, 1243, 1243, 5, 1275369872095706258, 5, 1362526242351192482, 1621302426323413958, 330621918119378710, 3161534610214738050, 1141216644991687718, 5, 853962772604082778, 5, 2341932996639775314, 529431006449130474, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4288
  | decide +kernel

theorem ok_root_9_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_0.r T3_9.r T4_4.r T5_9.r suffix4288 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_0.r T2_0.r T3_9.r T4_4.r T5_9.r ([7496298839883230] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_9_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_9.v).add T4_4.v).add T5_9.v) T1_0 T2_0 T3_9 T4_4 T5_9 suffix2324 = some suffix4289 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_0 T3_9 T4_4 T5_9 suffix2325 = some suffix4289
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2333)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
            · exact ok_root_9_4_9_b0
            · exact ok_root_9_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_9_4_9_b2
            · exact ok_root_9_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_9_4_9_b4
            · exact ok_root_9_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2332)
            · exact ok_root_9_4_9_b6
            · exact ok_root_9_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
            · exact ok_root_9_4_9_b8
            · exact ok_root_9_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
            · exact ok_root_9_4_9_b10
            · exact ok_root_9_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
            · exact ok_root_9_4_9_b12
            · exact ok_root_9_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
            · exact ok_root_9_4_9_b14
            · exact ok_root_9_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_9_4_9_b16
            · exact ok_root_9_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3468)
            · exact ok_root_9_4_9_b18
            · exact ok_root_9_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3824)
            · exact ok_root_9_4_9_b20
            · exact ok_root_9_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
            · exact ok_root_9_4_9_b22
            · exact ok_root_9_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4177)
            · exact ok_root_9_4_9_b24
            · exact ok_root_9_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4189)
            · exact ok_root_9_4_9_b26
            · exact ok_root_9_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
            · exact ok_root_9_4_9_b28
            · exact ok_root_9_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
            · exact ok_root_9_4_9_b30
            · exact ok_root_9_4_9_b31

theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix4289 = some suffix4296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_10 ([0, 8336385986342318, 260431939070214006, 8002040804847014, 7948645365026790, 9, 7949358086634766] ++ tail) = some tail from by
      intro tail
      rfl) suffix4296
  | decide +kernel

theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix4296 = some suffix4296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4296
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix1750 = some suffix4296 := by
  have h12 : allH [] run_root_9_4 suffix4296 = some suffix4296 := rfl
  have h11 := prepend (f := run_root_9_4) ok_root_9_4_11 h12
  have h10 := prepend (f := run_root_9_4) ok_root_9_4_10 h11
  have h9 := prepend (f := run_root_9_4) ok_root_9_4_9 h10
  have h8 := prepend (f := run_root_9_4) ok_root_9_4_8 h9
  have h7 := prepend (f := run_root_9_4) ok_root_9_4_7 h8
  have h6 := prepend (f := run_root_9_4) ok_root_9_4_6 h7
  have h5 := prepend (f := run_root_9_4) ok_root_9_4_5 h6
  have h4 := prepend (f := run_root_9_4) ok_root_9_4_4 h5
  have h3 := prepend (f := run_root_9_4) ok_root_9_4_3 h4
  have h2 := prepend (f := run_root_9_4) ok_root_9_4_2 h3
  have h1 := prepend (f := run_root_9_4) ok_root_9_4_1 h2
  have h0 := prepend (f := run_root_9_4) ok_root_9_4_0 h1
  exact h0

theorem ok_root_9_5 : run_root_9 T4_5 suffix4296 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 3395720752650930282, 17, 0, 3107490959691664398, 2486556962405027838, 0, 3500872829379802538, 2515209857552873066, 0, 1462307425401961266, 1115610479469607458, 3683975858231442594, 0, 1070027653084815358, 80146560484978686, 1488150515708858366, 584115079817878758, 8151324494642614, 313467922187624446, 7922514834378422, 2757850332435028122, 1596985680950746026, 2351747500035013362, 754688881344822878, 0, 980545766738247606, 674080820082716670, 7905050633912142] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix4325 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix4325 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix4325 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix4325 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix4325 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix4325 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1134 = some suffix4325 := by
  have h12 : allH [] run_root_9 suffix4325 = some suffix4325 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix4325 = some suffix4370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([4607991739227471290, 0, 0, 0, 3035432809393648238, 17, 0, 17, 17, 17, 17, 0, 17, 1, 0, 17, 1793117521063878654, 564772971845693438, 1905028254313230306, 0, 1, 1, 0, 1720381785180233086, 0, 7382336927313494, 7382121806184054, 0, 1, 7751266213067926, 0, 0, 1, 2702165671175814502, 1406759970429534206, 2116909151522126950, 493101485182156510, 1181861712228253334, 483557553012211534, 0, 1, 7645300398603926, 1768094837660020734, 2090203436237716550, 979920149957746686] ++ tail) = some tail from by
      intro tail
      rfl) suffix4370
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4370 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1211473713879064558, 1559864911493771262, 1, 1132743273240469462, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_0.v) T1_0 T2_0 L3 L4 L5 suffix0 = some suffix4375 := by
  have h12 : allH [] run_root suffix4375 = some suffix4375 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_00
