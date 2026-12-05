import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_09.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_8_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.l suffix2765 = some suffix2766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.l ([3165366438166465910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2766
  | decide +kernel

theorem ok_root_7_8_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.r suffix2766 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.l T5_1.l.r ([3228848519264980398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_8_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.l suffix2767 = some suffix2793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.l ([0, 871, 1255, 1616138666699255302, 1255, 2138687967300644366, 1760218893741149566, 871, 871, 871, 871, 13, 1255, 1652185219112865238, 1697177346590567830, 871, 1255, 2210903362732027670, 1255, 871, 871, 871, 871, 1255, 2039714199765749374, 2030628033242287654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2793
  | decide +kernel

theorem ok_root_7_8_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.r suffix2793 = some suffix2826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_9.r.r T3_7.r.r T4_8.l.r T5_1.l.r ([0, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 871, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 871, 1255, 871, 1255, 1255, 1255, 1255, 1255] ++ tail) = some tail from by
      intro tail
      rfl) suffix2826
  | decide +kernel

theorem ok_root_7_8_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_1.l suffix2249 = some suffix2826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_7.r T4_8.l T5_1.l suffix2250 = some suffix2826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
            · exact ok_root_7_8_1_b28_b0
            · exact ok_root_7_8_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2311)
            · exact ok_root_7_8_1_b28_b2
            · exact ok_root_7_8_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_7_8_1_b28_b4
            · exact ok_root_7_8_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_7_8_1_b28_b6
            · exact ok_root_7_8_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_7_8_1_b28_b8
            · exact ok_root_7_8_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
            · exact ok_root_7_8_1_b28_b10
            · exact ok_root_7_8_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2484)
            · exact ok_root_7_8_1_b28_b12
            · exact ok_root_7_8_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
            · exact ok_root_7_8_1_b28_b14
            · exact ok_root_7_8_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2569)
            · exact ok_root_7_8_1_b28_b16
            · exact ok_root_7_8_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
            · exact ok_root_7_8_1_b28_b18
            · exact ok_root_7_8_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_7_8_1_b28_b20
            · exact ok_root_7_8_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_7_8_1_b28_b22
            · exact ok_root_7_8_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_7_8_1_b28_b24
            · exact ok_root_7_8_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2732)
            · exact ok_root_7_8_1_b28_b26
            · exact ok_root_7_8_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2766)
            · exact ok_root_7_8_1_b28_b28
            · exact ok_root_7_8_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
            · exact ok_root_7_8_1_b28_b30
            · exact ok_root_7_8_1_b28_b31

theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_1.r suffix2826 = some suffix2953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.r T4_8.l T5_1.r ([0, 4034404789937759706, 3568968839158633430, 9, 9, 4467146427458978750, 3809427831672726922, 0, 1255, 1255, 1255, 507, 507, 1255, 507, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 507, 1255, 1255, 1255, 1255, 1255, 2633540106142615442, 2615859014274853666, 2908144419376395426, 9, 4609668733116855686, 4223714175111915538, 4451458243368396226, 9, 3012271928621239298, 9, 0, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 4611278984499091226, 0, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 963, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 963, 963, 1255, 1255, 1255, 1255, 4470208249515443042, 3021419934083533886, 2913193252214893434, 0, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2953
  | decide +kernel

theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_1.l suffix2953 = some suffix3166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_1.l ([0, 2086611116347095106, 2401973474798073550, 0, 5, 507, 507, 507, 507, 507, 5835501076412050, 6134705266980578, 5, 5, 97745458435365850, 507, 507, 6081851718055626, 6275442805462786, 871, 507, 5, 7357008872430234, 0, 6548250101880706, 1255, 5, 507, 507, 507, 507, 507, 1255, 1255, 6486625978283898, 6732976381024226, 1255, 1255, 5, 507, 507, 507, 6662633553434506, 507, 507, 7559378831039250, 169829659795536730, 6327824067303562, 6847230690105578, 809529025233734806, 1354464691814321090, 0, 1315, 1315, 2509948961385609626, 1315, 1315, 1315, 0, 1255, 1255, 1315, 1255, 1315, 1255, 1315, 1315, 1315, 1255, 1687738846720691566, 1948956859287514174, 0, 871, 1255, 32707522376758954, 1315, 2086605988223253170, 1619, 5, 43684636361235418, 871, 871, 5791503506912914, 6055514794186450, 871, 871, 7356738314763042, 7603123047865242, 871, 1315, 1315, 1315, 2433057188629970114, 1315, 304963027578666342, 1315, 871, 871, 135, 135, 871, 871, 1802456999238040878, 1315, 0, 1255, 1255, 1315, 1315, 1255, 1255, 413076476929223610, 1315, 507, 963, 1315, 1255, 1255, 1255, 232923816000519090, 1255, 1255, 1255, 1315, 1315, 1255, 1255, 1315, 1315, 871, 963, 1315, 963, 871, 1255, 1315, 1255, 0, 5914717469849234, 6143492920948434, 7101828046371314, 7312994114771546, 135, 135, 135, 135, 7286300901538578, 135, 0, 6354667596076818, 6557046178182994, 7506568005532354, 52718503067802402, 1315, 1315, 1315, 1315, 135, 1315, 135, 135, 1315, 1315, 135, 7647313848974066, 0, 1107030148423028038, 1237617022740016390, 871, 1152066282135555350, 566457945276779710, 764625124973956246, 1300764071467109710, 1381802536610188582, 1616156215935643158, 1670155611387522478, 1255657732219178254, 871, 871, 1026000548092390742, 1161099809539853590, 1652229156628319694, 1688205288758259094, 1399860855455247646, 0, 1255, 1255, 1025833826051902566, 9, 1255, 1255, 926754702969244798, 1255, 1453833785318665478, 1255, 9, 9, 1255, 1255, 1354728196647693526, 1315, 9, 1255, 1255, 1255, 1255657869658041574, 1255, 1255, 1255, 1462884913498934526, 9, 692290256437726478, 1255293115265747990] ++ tail) = some tail from by
      intro tail
      rfl) suffix3166
  | decide +kernel

theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_1.r suffix3166 = some suffix3234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_9.r T3_7.r T4_8.r T5_1.r ([0, 2541986534563660686, 9, 0, 1255, 1255, 1315, 1255, 9, 9, 0, 1255, 1255, 1315, 1255, 1255, 9, 963, 963, 963, 963, 1255, 1255, 1255, 1255, 1255, 1255, 1315, 1315, 1255, 1255, 1255, 1315, 963, 963, 963, 963, 1255, 1255, 1255, 1255, 3528305613512402062, 0, 6777008335419306, 9, 1315, 963, 963, 1315, 1315, 1315, 1750355462691752282, 0, 1255, 1255, 1255, 1255, 1255, 1255, 1315, 1255, 1255, 1255, 1255, 1255, 1255, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3234
  | decide +kernel

theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_6 T2_9 T3_7 T4_8 T5_1 suffix1124 = some suffix3234 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_7 T4_8 T5_1 suffix1125 = some suffix3234
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1266)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix3234 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_2 ([0, 4609657042186510398, 4213278797599973382, 4501061272185823238, 3381001012786448058, 2903311700698695810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix3240 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix3240 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix516 = some suffix3241 := by
  have h12 : allH [] run_root_7_8 suffix3241 = some suffix3241 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

theorem ok_root_7_9 : run_root_7 T4_9 suffix3241 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 0, 1815081991117207314, 321078642522152206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix159 = some suffix3245 := by
  have h12 : allH [] run_root_7 suffix3245 = some suffix3245 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add v.v) T1_6 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix3245 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_8.v).add T4_1.v).add v.v) T1_6 T2_9 T3_8 T4_1 v

theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix3247 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_0 ([0, 2408429084770694842] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_2 : run_root_8_1 T5_2 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_3 : run_root_8_1 T5_3 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix3249 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix3249 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_8_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_10.l suffix3251 = some suffix3254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_10.l ([0, 1640444957513041826, 1189891480914061602] ++ tail) = some tail from by
      intro tail
      rfl) suffix3254
  | decide +kernel

theorem ok_root_8_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_10.r suffix3254 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_1.l T5_10.r ([0, 2099671381341865602, 2748189383323276602, 1648959574993123418, 2459580508951017290, 1415788343104890882, 1848107518231975714, 879763230592354690, 1298466053561841914, 2693161274869344850, 3098766166168172946, 2440959343918336850, 2972383669847956210, 2036401083913792218, 2441865418054150722, 1666921196658576422, 2171385540441516978] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_8_1_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_10.l suffix3271 = some suffix3288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_10.l ([0, 1731013930121167838, 1920736689515085830, 1253491632290907506, 1398275324321063110, 1150542159323776450, 1290628737575215646, 619099811267356474, 745719571068224430, 2297416349575432154, 2369992913898177618, 1990925284452206930, 2045549022908204498, 13, 13, 1334222173544958474, 1388740358792390482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3288
  | decide +kernel

theorem ok_root_8_1_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_10.r suffix3288 = some suffix3532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.l T4_1.r T5_10.r ([0, 2226392296510390550, 2857106594241753094, 2380235062380806150, 2713615221115125766, 1748746853361173166, 0, 923, 923, 923, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1497354514559321098, 1965816836090913182, 1714072423459799046, 2236515680950509574, 618325755032413442, 960708877681161058, 798971118284472818, 0, 923, 1163, 1, 1, 923, 923, 923, 923, 575871086618787846, 1163, 1, 1, 8637719531118614, 1163, 981247026783428614, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1804904045800669190, 923, 923, 923, 923, 2801590808860960394, 3652428012545676418, 2919326515036537206, 3433013193179217926, 2540038879883896922, 2670822614011737386, 2413938100476207770, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 2072812511763171298, 2550101712520857274, 2163394678619784202, 2703853021680730414, 1424021487096407906, 1842574776560289306, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 13, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3532
  | decide +kernel

theorem ok_root_8_1_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_10.l suffix3532 = some suffix3533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_10.l ([427973903993854298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3533
  | decide +kernel

theorem ok_root_8_1_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_10.r suffix3533 = some suffix3534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.r T4_1.l T5_10.r ([788235485016045674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3534
  | decide +kernel

theorem ok_root_8_1_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_10.l suffix3534 = some suffix3541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.l.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_10.l ([0, 699355364321085274, 799208613210522262, 115233215602673002, 1630311859038825226, 1657984368474711962, 924799228605130970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3541
  | decide +kernel

theorem ok_root_8_1_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.l suffix3542 = some suffix3543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.l ([1041255101654582506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3543
  | decide +kernel

theorem ok_root_8_1_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.r suffix3543 = some suffix3556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3556
  | decide +kernel

theorem ok_root_8_1_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.l suffix3556 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_8_1_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.r suffix3576 = some suffix3605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3605
  | decide +kernel

theorem ok_root_8_1_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.l suffix3605 = some suffix3606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.l ([4644258291325106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3606
  | decide +kernel

theorem ok_root_8_1_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.r suffix3606 = some suffix3607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.r ([1095221100125615906] ++ tail) = some tail from by
      intro tail
      rfl) suffix3607
  | decide +kernel

theorem ok_root_8_1_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.l suffix3607 = some suffix3608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.l ([752969897984710046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3608
  | decide +kernel

theorem ok_root_8_1_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.r suffix3608 = some suffix3615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.r ([0, 2660577345129791494, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3615
  | decide +kernel

theorem ok_root_8_1_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.l suffix3615 = some suffix3616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.l ([5492604669187822] ++ tail) = some tail from by
      intro tail
      rfl) suffix3616
  | decide +kernel

theorem ok_root_8_1_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.r suffix3616 = some suffix3645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.r ([0, 923, 1163, 923, 923, 923, 923, 1163, 1163, 1163, 1163, 7428032383395762, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3645
  | decide +kernel

theorem ok_root_8_1_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.l suffix3645 = some suffix3667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.l ([0, 923, 923, 923, 923, 8030591304815794, 8672526365118806, 21, 8496466923188918, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3667
  | decide +kernel

theorem ok_root_8_1_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.r suffix3667 = some suffix3700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1163, 621135094577618950, 1163, 8197442211414990, 1163, 162005581917429766, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3700
  | decide +kernel

theorem ok_root_8_1_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.l suffix3700 = some suffix3701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.l ([6495371612244386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3701
  | decide +kernel

theorem ok_root_8_1_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.r suffix3701 = some suffix3708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.r ([0, 1163, 923, 923, 923, 923, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix3708
  | decide +kernel

theorem ok_root_8_1_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.l suffix3708 = some suffix3709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.l ([5777589946431082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3709
  | decide +kernel

theorem ok_root_8_1_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.r suffix3709 = some suffix3734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.l T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.r ([0, 5785870338393302, 496924150422566082, 999357529707913222, 1922286704939737094, 21, 1163, 8795182075035982, 855391875121225734, 405304591527821318, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 21, 1379, 5953125163660894, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3734
  | decide +kernel

theorem ok_root_8_1_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.l suffix3734 = some suffix3735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.l ([2242800832358140442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3735
  | decide +kernel

theorem ok_root_8_1_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.r suffix3735 = some suffix3749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.l T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3749
  | decide +kernel

theorem ok_root_8_1_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.l suffix3749 = some suffix3780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3780
  | decide +kernel

theorem ok_root_8_1_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.r suffix3780 = some suffix3813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.l T4_1.r.r T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3813
  | decide +kernel

theorem ok_root_8_1_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.l suffix3813 = some suffix3814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.l ([2035634794551266194] ++ tail) = some tail from by
      intro tail
      rfl) suffix3814
  | decide +kernel

theorem ok_root_8_1_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.r suffix3814 = some suffix3815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.l T5_10.r.r ([1463817233179343078] ++ tail) = some tail from by
      intro tail
      rfl) suffix3815
  | decide +kernel

theorem ok_root_8_1_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.l suffix3815 = some suffix3823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.l ([0, 923, 923, 923, 923, 923, 923, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix3823
  | decide +kernel

theorem ok_root_8_1_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.r suffix3823 = some suffix3847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.l T3_8.r.r T4_1.r.r T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix3847
  | decide +kernel

theorem ok_root_8_1_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.l suffix3847 = some suffix3848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.l ([477548684329781606] ++ tail) = some tail from by
      intro tail
      rfl) suffix3848
  | decide +kernel

theorem ok_root_8_1_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.r suffix3848 = some suffix3878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.l T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3878
  | decide +kernel

theorem ok_root_8_1_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.l suffix3878 = some suffix3911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3911
  | decide +kernel

theorem ok_root_8_1_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.r suffix3911 = some suffix3944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.l T4_1.r.r T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3944
  | decide +kernel

theorem ok_root_8_1_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.l suffix3944 = some suffix3945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.l ([572432139235126638] ++ tail) = some tail from by
      intro tail
      rfl) suffix3945
  | decide +kernel

theorem ok_root_8_1_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.r suffix3945 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.l T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_8_1_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.l suffix3958 = some suffix3972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 843, 923, 923, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix3972
  | decide +kernel

theorem ok_root_8_1_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.r suffix3972 = some suffix4005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_6.l.r T2_9.l.r T3_8.r.r T4_1.r.r T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 843, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 843, 923, 843, 843, 843, 843, 923, 923, 923, 923, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix4005
  | decide +kernel

theorem ok_root_8_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_10.r.v) T1_6.l T2_9.l T3_8.r T4_1.r T5_10.r suffix3541 = some suffix4005 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.l T3_8.r T4_1.r T5_10.r suffix3542 = some suffix4005
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
            · exact ok_root_8_1_10_b7_b0
            · exact ok_root_8_1_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
            · exact ok_root_8_1_10_b7_b2
            · exact ok_root_8_1_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_8_1_10_b7_b4
            · exact ok_root_8_1_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_8_1_10_b7_b6
            · exact ok_root_8_1_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
            · exact ok_root_8_1_10_b7_b8
            · exact ok_root_8_1_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_8_1_10_b7_b10
            · exact ok_root_8_1_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_8_1_10_b7_b12
            · exact ok_root_8_1_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3709)
            · exact ok_root_8_1_10_b7_b14
            · exact ok_root_8_1_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
            · exact ok_root_8_1_10_b7_b16
            · exact ok_root_8_1_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
            · exact ok_root_8_1_10_b7_b18
            · exact ok_root_8_1_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
            · exact ok_root_8_1_10_b7_b20
            · exact ok_root_8_1_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3823)
            · exact ok_root_8_1_10_b7_b22
            · exact ok_root_8_1_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3848)
            · exact ok_root_8_1_10_b7_b24
            · exact ok_root_8_1_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3911)
            · exact ok_root_8_1_10_b7_b26
            · exact ok_root_8_1_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_8_1_10_b7_b28
            · exact ok_root_8_1_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
            · exact ok_root_8_1_10_b7_b30
            · exact ok_root_8_1_10_b7_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
