import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_00.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_3.l suffix4112 = some suffix4167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_3.l ([0, 871300625818722278, 709663195551244054, 7647486715260350, 0, 1275, 1275, 1217427031953162238, 492787913719189454, 1275, 1275, 1802239863819427838, 1275, 1275, 745085443641081854, 475326506605297662, 7401092859719342, 5, 231983429570449406, 682906160917269458, 0, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 35130989947054994, 2045852006450470558, 1290092173070224542, 2507646687065938318, 682871483459685446, 16645898411859966, 8205278915907094, 8311174343486274, 440019293896187822, 152277313866968018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4167
  | decide +kernel

theorem ok_root_3_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_3.r suffix4167 = some suffix4171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.r T4_4.l T5_3.r ([0, 9, 800403873292376378, 1151350616030513466] ++ tail) = some tail from by
      intro tail
      rfl) suffix4171
  | decide +kernel

theorem ok_root_3_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_3.l suffix4171 = some suffix4210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_3.l ([0, 5, 7888997499301118, 7595028554014446, 0, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 1275, 999798173571225746, 17, 8838322409613722, 2206511966334228446, 8356035275942794, 1061994232396389354, 8874198065326586, 17, 8539452341717626, 17, 8644998253829790, 8610250280381130, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4210
  | decide +kernel

theorem ok_root_3_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_3.r suffix4210 = some suffix4211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_0.r T3_3.r T4_4.r T5_3.r ([386974728015480674] ++ tail) = some tail from by
      intro tail
      rfl) suffix4211
  | decide +kernel

theorem ok_root_3_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_3.v).add T4_4.v).add T5_3.v) T1_6 T2_0 T3_3 T4_4 T5_3 suffix2246 = some suffix4211 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_0 T3_3 T4_4 T5_3 suffix2247 = some suffix4211
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
            · exact ok_root_3_4_3_b0
            · exact ok_root_3_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
            · exact ok_root_3_4_3_b2
            · exact ok_root_3_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
            · exact ok_root_3_4_3_b4
            · exact ok_root_3_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_3_4_3_b6
            · exact ok_root_3_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_4_3_b8
            · exact ok_root_3_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_4_3_b10
            · exact ok_root_3_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_4_3_b12
            · exact ok_root_3_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
            · exact ok_root_3_4_3_b14
            · exact ok_root_3_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4031)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
            · exact ok_root_3_4_3_b16
            · exact ok_root_3_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
            · exact ok_root_3_4_3_b18
            · exact ok_root_3_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
            · exact ok_root_3_4_3_b20
            · exact ok_root_3_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
            · exact ok_root_3_4_3_b22
            · exact ok_root_3_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_3_4_3_b24
            · exact ok_root_3_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
            · exact ok_root_3_4_3_b26
            · exact ok_root_3_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_3_4_3_b28
            · exact ok_root_3_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4210)
            · exact ok_root_3_4_3_b30
            · exact ok_root_3_4_3_b31

theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix4211 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_4 ([0, 530100304087512986, 8039478940988898, 1434866423761581890, 998501663498106114, 21, 737621956914902938] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix4218 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix4218 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_7 : run_root_3_4 T5_7 suffix4218 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix4218 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix4218 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix4218 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix4218 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1672 = some suffix4218 := by
  have h12 : allH [] run_root_3_4 suffix4218 = some suffix4218 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

theorem ok_root_3_5 : run_root_3 T4_5 suffix4218 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 2345128674505791522, 5, 0, 1353950728850250306, 178811375022774666, 0, 990789078013601066, 270213342874781738, 0, 351279449446851438, 8812071339542346, 1279021369891254810, 0, 900095399571096046, 1219151682797237118, 1966107107461424138, 8891995890959946, 593612502344128090, 404840177344095658, 1052597309167146482, 8697302752913682, 8187970090076178, 666531355471665042, 8918788055811626, 0, 8039548331123898, 989608839842841534, 125484869788653162] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix4247 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix4247 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix4247 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix4247 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix4247 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix4247 = some suffix4247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4247
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1056 = some suffix4247 := by
  have h12 : allH [] run_root_3 suffix4247 = some suffix4247 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix4247 = some suffix4292 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 2748778446666301514, 0, 3593411376304887866, 5, 0, 5, 5, 5, 5, 0, 5, 13, 0, 5, 2657871445430483850, 2550915351182960666, 2907931145951777898, 0, 13, 13, 0, 1724341405721041018, 0, 1191918523466180810, 791665538989877250, 0, 13, 1390520628732110578, 0, 0, 13, 2210175986761209202, 1759851920154378998, 1409625693201045154, 837669217617536194, 774618746166395870, 1436648088308007970, 0, 13, 981063048304043378, 431039341765469070, 1968072012610376654, 1125521671460323518] ++ tail) = some tail from by
      intro tail
      rfl) suffix4292
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix4292 = some suffix4297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2638836682408858546, 1642595602264425342, 13, 1859291708565569542, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4297
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix4297 = some suffix4298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4298
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix4298 = some suffix4302 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([13, 7251264599091762, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4302
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4302 = some suffix4318 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1228087897165404666, 0, 21, 755439081504118994, 0, 8029675344464810, 8082468629720110, 8293522723433394, 0, 21, 21, 0, 0, 8055753472543782, 8205355207494734, 7822588175428370] ++ tail) = some tail from by
      intro tail
      rfl) suffix4318
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4318 = some suffix4350 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2164800649366083986, 544820440032351658, 0, 0, 35605542923672982, 8856061235698538, 432344693599419354, 8873859009883174, 882703493121776586, 0, 8249087985118342, 8433667988524034, 288227972942371990, 0, 179492298340441822, 8935778584685982, 999762319405751622, 1697143416984444542, 0, 8258038218935622, 8513055463754966, 8213756624751758, 269634061119696254, 8345920603614550, 306242714436795854, 8732116633939390, 423292864387932158, 8767738224520982, 0, 0, 710810627863342790, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4350
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4350 = some suffix4365 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2201119365519120570, 5, 2543493808474036586, 0, 0, 0, 5, 2039248738886622526, 1044753029762719742, 558442383902392318, 0, 1597931253347590142, 0, 2885278919728262926, 2039010821561790254] ++ tail) = some tail from by
      intro tail
      rfl) suffix4365
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4365 = some suffix4375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1, 5, 1052235198806105846, 7232942150848150, 709768319346941862, 3066489988158855738, 2850195026800023810, 5, 5, 3056369652148473678] ++ tail) = some tail from by
      intro tail
      rfl) suffix4375
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_0.v) T1_6 T2_0 L3 L4 L5 suffix0 = some suffix4375 := by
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_00
