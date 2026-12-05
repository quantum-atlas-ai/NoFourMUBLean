import MUB6Joint.FirstArithmetic.Parts.Slab09_02.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_6_11_b20_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.l T5_11.l.r suffix2095 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.l T5_11.l.r ([0, 3001833916848447134, 3725503363256086382, 3145949826478333254, 3770781741713821166, 2758437605090524122, 3742920091297160550, 3037705294726232874, 3806375613164997594, 3172961864283192438, 4472792488388104070, 3645910304932854966, 4446105880892616094, 3082705308527622658, 4553145382446849026, 3546629103798974834, 2339, 3415506423561403790, 3923424759154871798, 9, 3923627369941855502, 3397263485547568166, 4004058878897261726, 3464923496930483018, 3995351047452674994, 4382562973620047318, 3816344498547371086, 4346780870932327622, 3833989087488678770, 4553154805420116998, 3870159218995976826, 4499481440935201530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_2_6_11_b20_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.l suffix2127 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.l ([3074596022961830154] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_2_6_11_b20_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.r suffix2128 = some suffix2158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.r ([0, 9, 3770993182953540862, 9, 9, 3145853829664414322, 2335, 9, 3743928223199578794, 3681948636778712010, 4365318636976204926, 9, 4248462841823620082, 3690815351948802274, 2339, 3672871889118628034, 2343, 9, 9, 9, 9, 9, 9, 21, 4283968245538401302, 21, 3861284399222843890, 4409743957620361818, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2158
  | decide +kernel

theorem ok_root_2_6_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.r T4_6.l T5_11.l suffix1716 = some suffix2158 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_2.l T3_2.r T4_6.l T5_11.l suffix1717 = some suffix2158
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2048)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1881)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1783)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1751)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1718)
            · exact ok_root_2_6_11_b20_b0
            · exact ok_root_2_6_11_b20_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1752)
            · exact ok_root_2_6_11_b20_b2
            · exact ok_root_2_6_11_b20_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1848)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1815)
            · exact ok_root_2_6_11_b20_b4
            · exact ok_root_2_6_11_b20_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1849)
            · exact ok_root_2_6_11_b20_b6
            · exact ok_root_2_6_11_b20_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1948)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1915)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1882)
            · exact ok_root_2_6_11_b20_b8
            · exact ok_root_2_6_11_b20_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1916)
            · exact ok_root_2_6_11_b20_b10
            · exact ok_root_2_6_11_b20_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2014)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1981)
            · exact ok_root_2_6_11_b20_b12
            · exact ok_root_2_6_11_b20_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2015)
            · exact ok_root_2_6_11_b20_b14
            · exact ok_root_2_6_11_b20_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2090)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2052)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2050)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2049)
            · exact ok_root_2_6_11_b20_b16
            · exact ok_root_2_6_11_b20_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2051)
            · exact ok_root_2_6_11_b20_b18
            · exact ok_root_2_6_11_b20_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2076)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2053)
            · exact ok_root_2_6_11_b20_b20
            · exact ok_root_2_6_11_b20_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2077)
            · exact ok_root_2_6_11_b20_b22
            · exact ok_root_2_6_11_b20_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2094)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2092)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2091)
            · exact ok_root_2_6_11_b20_b24
            · exact ok_root_2_6_11_b20_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2093)
            · exact ok_root_2_6_11_b20_b26
            · exact ok_root_2_6_11_b20_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2095)
            · exact ok_root_2_6_11_b20_b28
            · exact ok_root_2_6_11_b20_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2128)
            · exact ok_root_2_6_11_b20_b30
            · exact ok_root_2_6_11_b20_b31

theorem ok_root_2_6_11_b21_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.l suffix2159 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.l ([0, 1, 1, 1, 1, 2127645822170292222, 1, 1, 2605202815219859454, 1, 2217567912360361982, 1, 2469840229285363710, 2937472201508527598, 1, 1, 1, 1, 3333845467892826110, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_2_6_11_b21_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.r suffix2179 = some suffix2180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.r ([2424338500196245390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2180
  | decide +kernel

theorem ok_root_2_6_11_b21_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.l suffix2180 = some suffix2202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.l ([0, 1, 1, 2307904405288689662, 1, 2452151723469823998, 2776427819444682750, 1, 5, 2704150872715255806, 3027742140340903270, 2839408553813352318, 5, 1, 1, 1, 1, 1, 3518616476779560958, 1, 3644875801926901750, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2202
  | decide +kernel

theorem ok_root_2_6_11_b21_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.r suffix2202 = some suffix2203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.r ([2722033652400659926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2203
  | decide +kernel

theorem ok_root_2_6_11_b21_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.l suffix2203 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.l ([0, 1442685511919726590, 1, 1685977065042411518, 2486743455490121270, 275537499702972414, 978516967282732558, 2180533865604217738, 2319, 2639531506023800278, 2319, 2811002560326933734, 2319, 2306291608121318146, 2319, 2504757854729689698, 1, 2883165035802374142, 1, 2314858725990256526, 2612413235321147030, 2981673221344996338, 3080944887337717758, 1, 3432270145090502654, 3571530423219879262, 2319, 3116499641186564978, 2335, 3242846815645391610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_2_6_11_b21_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.r suffix2233 = some suffix2234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.r ([2252178043512929678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2234
  | decide +kernel

theorem ok_root_2_6_11_b21_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.l suffix2234 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.l ([0, 1929330109190930430, 2622124122985176494, 2145696619738636286, 2721427614945426830, 1433714780892409102, 13, 1722209039549422790, 13, 2327, 2928377599627369574, 2641030998019546718, 2991669843826056238, 2327, 2640112133920479786, 6899877897034730, 2739398033682078258, 3027526677498507110, 1, 9, 1, 2783989825686326686, 3054003494098762666, 2892410468110134590, 13, 3626171502820859790, 3616883078687145190, 3581544456153210502, 3635161359811067070, 2335, 3306178685229046458, 3288656866985294794, 3351452175838108346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_2_6_11_b21_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.r suffix2267 = some suffix2268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.r ([2613323632159751162] ++ tail) = some tail from by
      intro tail
      rfl) suffix2268
  | decide +kernel

theorem ok_root_2_6_11_b21_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.l suffix2268 = some suffix2299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.l ([0, 2650194333399367678, 1, 2902440227752665086, 5, 2319, 2973395136710450518, 2327, 3081679534156684438, 2911437910064521214, 5, 3073638328998829702, 5, 2323, 3090576469227740214, 2323, 5, 1, 3545830717441638398, 1, 3459747882067533822, 1, 3779539060541202430, 3842062553588964814, 3599785351293960190, 3906056883332579326, 5, 3923433659788845054, 3904901524823743894, 4256797287134535550, 3905218278510828718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2299
  | decide +kernel

theorem ok_root_2_6_11_b21_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.r suffix2299 = some suffix2300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.r ([3090756677406825526] ++ tail) = some tail from by
      intro tail
      rfl) suffix2300
  | decide +kernel

theorem ok_root_2_6_11_b21_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.l suffix2300 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.l ([0, 5, 5, 5, 2983391427599277566, 5, 3064597095626317158, 5, 5, 5, 3181602330550213694, 5, 5, 5, 3744077345192067070, 1, 5, 4040862552865914878, 3824338443211644214, 3987105333372788502, 5, 3960258717613563686, 5, 5, 4176062604906602006, 5, 4086254641069694294, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_2_6_11_b21_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.r suffix2328 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_2_6_11_b21_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.l suffix2329 = some suffix2362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.l ([0, 2319, 2864895887887309854, 2319, 3009301398320847706, 2319, 2603458815160818130, 2319, 2792944250751596858, 2319, 3045162760930335426, 2323, 3162529107166632466, 2319, 2891583638644807802, 2319, 3063098656128317418, 2319, 3625406192895245494, 2327, 3850674435598154878, 2319, 3332672346284382834, 2319, 3481484819631290882, 2323, 3814557240149670850, 2323, 4021863835156618066, 2319, 3517319828229257570, 2319, 3733598438135634170] ++ tail) = some tail from by
      intro tail
      rfl) suffix2362
  | decide +kernel

theorem ok_root_2_6_11_b21_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.r suffix2362 = some suffix2363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.r ([3368780351903111658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2363
  | decide +kernel

theorem ok_root_2_6_11_b21_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.l suffix2363 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.l ([0, 2327, 3099624079309675250, 2327, 3153887142602611410, 2327, 2919308922856913154, 2327, 3009596419448404250, 2327, 3243818226374678978, 2327, 5, 2327, 3171475317969680322, 2327, 3234785137107408874, 2327, 3869031881567689730, 4139819449567944134, 3869313347778255834, 2327, 3535827082137868738, 2327, 3572102169576815050, 2327, 3995211655943297746, 2327, 3941485068064660130, 2327, 3760954287233300666, 2327, 3788239767595153610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_2_6_11_b21_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.r suffix2396 = some suffix2397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.r ([3459811066379245794] ++ tail) = some tail from by
      intro tail
      rfl) suffix2397
  | decide +kernel

theorem ok_root_2_6_11_b21_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.l suffix2397 = some suffix2398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.l ([3009805698714718206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2398
  | decide +kernel

theorem ok_root_2_6_11_b21_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.r suffix2398 = some suffix2398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.l T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2398
  | decide +kernel

theorem ok_root_2_6_11_b21_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.l suffix2398 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.l ([3307448417941237430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_2_6_11_b21_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.r suffix2399 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.l T4_6.l.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_2_6_11_b21_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.l suffix2399 = some suffix2400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.l ([3296643169510256030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2400
  | decide +kernel

theorem ok_root_2_6_11_b21_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.r suffix2400 = some suffix2400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.l T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2400
  | decide +kernel

theorem ok_root_2_6_11_b21_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.l suffix2400 = some suffix2401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.l ([3396795621873118090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2401
  | decide +kernel

theorem ok_root_2_6_11_b21_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.r suffix2401 = some suffix2402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.l T3_2.r.r T4_6.l.r T5_11.r.r ([3625881481698556626] ++ tail) = some tail from by
      intro tail
      rfl) suffix2402
  | decide +kernel

theorem ok_root_2_6_11_b21_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.l suffix2402 = some suffix2403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.l ([4184572180485070846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2403
  | decide +kernel

theorem ok_root_2_6_11_b21_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.r suffix2403 = some suffix2403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.l T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2403
  | decide +kernel

theorem ok_root_2_6_11_b21_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.l suffix2403 = some suffix2404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.l ([4608505131368038054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2404
  | decide +kernel

theorem ok_root_2_6_11_b21_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.r suffix2404 = some suffix2405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.l T4_6.l.r T5_11.r.r ([4175645602467552194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2405
  | decide +kernel

theorem ok_root_2_6_11_b21_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.l suffix2405 = some suffix2430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.l ([0, 4093779771305315926, 1, 4436053789267471942, 4093780596416511022, 3733492033514056586, 17, 4039737220156287818, 3859593493392382562, 4309952343343123758, 17, 4607251907710237902, 4237895681677302634, 3949664644160457298, 17, 4273924246529755626, 3994701405155662218, 4463075266655604070, 17, 4192859418265324362, 17, 4607199096507591806, 17, 4336974494940424802, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2430
  | decide +kernel

theorem ok_root_2_6_11_b21_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.r suffix2430 = some suffix2431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.l T5_11.r.r ([3769521149312141530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2431
  | decide +kernel

theorem ok_root_2_6_11_b21_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.l suffix2431 = some suffix2463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.l ([0, 4481397846205873582, 4300999213271424070, 4337678473726000398, 4274267886442634270, 4373012826341641042, 3994816011609905738, 4301368648558164754, 3986072694998932042, 4607577569167686710, 4499104777636199298, 4607850402502245378, 4490370300063710050, 4607226232462936514, 4192912822797793658, 4607560595473783226, 4175179899113929074, 9, 9, 1, 4445061332061367130, 4174845501169068674, 9, 4283037591152859810, 4607454354894703638, 4472082947675839330, 4607674385943276530, 4607287873698904962, 4607190807279479378, 4273924633051318738, 4607454801588120130, 4436115998219557362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2463
  | decide +kernel

theorem ok_root_2_6_11_b21_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.r suffix2463 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.l.r T3_2.r.r T4_6.l.r T5_11.r.r ([4175118326697703586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_2_6_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.r T4_6.l T5_11.r suffix2158 = some suffix2464 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_2.l T3_2.r T4_6.l T5_11.r suffix2159 = some suffix2464
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2397)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2268)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2203)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2180)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2179)
            · exact ok_root_2_6_11_b21_b0
            · exact ok_root_2_6_11_b21_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2202)
            · exact ok_root_2_6_11_b21_b2
            · exact ok_root_2_6_11_b21_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2234)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2233)
            · exact ok_root_2_6_11_b21_b4
            · exact ok_root_2_6_11_b21_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2267)
            · exact ok_root_2_6_11_b21_b6
            · exact ok_root_2_6_11_b21_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2300)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2299)
            · exact ok_root_2_6_11_b21_b8
            · exact ok_root_2_6_11_b21_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2328)
            · exact ok_root_2_6_11_b21_b10
            · exact ok_root_2_6_11_b21_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2363)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2362)
            · exact ok_root_2_6_11_b21_b12
            · exact ok_root_2_6_11_b21_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2396)
            · exact ok_root_2_6_11_b21_b14
            · exact ok_root_2_6_11_b21_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2402)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2398)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2398)
            · exact ok_root_2_6_11_b21_b16
            · exact ok_root_2_6_11_b21_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2399)
            · exact ok_root_2_6_11_b21_b18
            · exact ok_root_2_6_11_b21_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2400)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2400)
            · exact ok_root_2_6_11_b21_b20
            · exact ok_root_2_6_11_b21_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2401)
            · exact ok_root_2_6_11_b21_b22
            · exact ok_root_2_6_11_b21_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2405)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2403)
            · exact ok_root_2_6_11_b21_b24
            · exact ok_root_2_6_11_b21_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2404)
            · exact ok_root_2_6_11_b21_b26
            · exact ok_root_2_6_11_b21_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2431)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2430)
            · exact ok_root_2_6_11_b21_b28
            · exact ok_root_2_6_11_b21_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2463)
            · exact ok_root_2_6_11_b21_b30
            · exact ok_root_2_6_11_b21_b31

theorem ok_root_2_6_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.r T4_6.r T5_11.l suffix2464 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.r T4_6.r T5_11.l ([0, 9, 2309447165385412150, 9, 0, 9, 9, 9, 9, 9, 2039073407824309966, 882702512383072802, 1345695747279350806, 9, 9, 9, 9, 9, 9, 9, 2697651963774061570, 3453932770106310110, 2625595327204239074, 0, 17, 2634041105485823622, 17, 1391609090465925026, 1886946237430077794, 2291751045426526874, 17, 3201441513632439018, 17, 17, 2343, 17, 9, 3416132642676042966, 9, 9, 2343, 9, 9, 3345335445446961930, 4123268084197465118, 9, 3210394904516511514, 2343, 17, 3934117685827082562, 3327086095045162978, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 4194411472972491162, 9, 21, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_2_6_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.r T4_6.r T5_11.r suffix2532 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.r T4_6.r T5_11.r ([0, 2750110676969070374, 2488533459023739890, 2821043368438692690, 2722931591185242906, 3335279205951740794, 5, 0, 3037567307233631186, 5, 5, 2839242485274876274, 3072840328043092338, 2911493541509208626, 5, 3244750233665542682, 5, 5, 2580438669445829950, 5, 3172728390885054554, 5, 4032080443972001134, 3824567536544914386, 9, 5, 3689710330462083714, 3599343669465168386, 3698963820078029586, 3617547183777380978, 4149261686596967306, 5, 5, 5, 3665296069547267902, 3815490063576520978, 4050218203111070114, 5, 3460422299910412458, 3555947980731193490, 5, 9, 3334400450120534658, 3617529590987897522, 9, 4329906747583093918, 4365355827197663378, 4112771618957613234, 9, 4059251790603073826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_2_6_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_6.l T5_11.l suffix2582 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_6.l T5_11.l ([0, 2444187967071734942, 2984932183364255006] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_2_6_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_6.l T5_11.r suffix2585 = some suffix2588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_6.l T5_11.r ([0, 3083207083105984182, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2588
  | decide +kernel

theorem ok_root_2_6_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_6.r T5_11.l suffix2588 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_6.r T5_11.l ([4602393286659808090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_2_6_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_6.r T5_11.r suffix2589 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_6.r T5_11.r ([3736081586152544522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_2_6_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_6.l T5_11.l suffix2590 = some suffix2756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_6.l T5_11.l ([0, 13, 0, 13, 2444091210174303382, 13, 2732497508068592878, 13, 2323, 2201288256227043610, 2323, 13, 21, 13, 13, 13, 2840522327103965354, 13, 21, 13, 3371058676463709550, 13, 4114240575456538174, 13, 21, 21, 2669715393578617170, 0, 13, 3120075356666092982, 5, 2354612953554372866, 3237388849546582914, 2544010428298594610, 3593279348313955234, 13, 3273153764312262738, 3881588314607958122, 21, 3074762282583337642, 4609742636881608230, 21, 4609822527316278630, 21, 21, 2408167966055167682, 0, 1894955520912934794, 2323, 2347, 2323, 1624845096748217538, 2323, 1733221758874858310, 2331, 13, 2416981652474717738, 2255322656149415306, 4610155579083711374, 1921968323150836630, 3555367936147436262, 2066329801890050542, 4164295097671335942, 2507000866866764010, 2323, 2339, 2323, 2371875286103463498, 2323, 2660325564379485426, 2331, 13, 3510476751646500922, 13, 4609359948304475770, 2578979296630027506, 3744215332285747846, 2876401589906117478, 2347, 3030302430864749586, 0, 2347, 2331, 2391195904433964562, 2343, 1868734367899464134, 2331, 2076155294885466446, 2331, 2426688140357616842, 3444572025955631750, 2634143994168755258, 4287422627150368998, 2246799242443419710, 2331, 1, 3056688104382038022, 3110874642520098850, 2347, 3557074052724746282, 2343, 3065988180063523718, 2331, 3647506685196177950, 2343, 21, 4609540594159208018, 21, 4609664413410223746, 3263983836567515566, 2347, 3764274846779305990, 4609453986210898198, 13, 4069996229165106914, 13, 4212985518480474398, 4474591567454781446, 3591761446291221606, 4609874612368886798, 3083180143757752250, 0, 13, 4608067204282928374, 3735982186515667578, 4608327449118378882, 3289888329478092818, 4607548814955591930, 3825878386136315666, 2339, 21, 21, 21, 13, 4607847500562568826, 3924983838018548986, 4608164885542176162, 21, 4176227062748543498, 4607373614099868242, 4419474777261660482, 4607664323171993978, 21, 21, 4151061019830818162, 0, 21, 4608547883885284042, 21, 4608741775729183378, 4537570495163266594, 2339, 4411549699311662698, 2347, 21, 21, 4608416080789292378, 21, 21, 21, 21, 4607902143983356170, 21, 21, 4608287228792906758, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2756
  | decide +kernel

theorem ok_root_2_6_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_6.l T5_11.r suffix2756 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_6.l T5_11.r ([0, 0, 3091687006397275854, 5, 5, 5, 3118365990681844998, 3207726993944615746, 3289635301592406914, 5, 3307991060499668414, 5, 3424724398072929090, 5, 3546436731169413578, 5, 3942023266541297662, 4167282884958232382, 4589710811647221758, 4022047634347793566, 4491054433345478086, 4004358828542925754, 4607988500896554326, 4193166549206440890, 4608288254918343618, 5, 3509468100376402450, 0, 5, 3370814795946138298, 5, 5, 5, 5, 5, 21, 4356276641417141374, 5, 5, 5, 21, 5, 21, 5, 5, 0, 2323, 3198346480754628994, 2323, 3306705662062368994, 2323, 3143776258937067218, 2331, 3279288893387576930, 3181196604430989026, 3378490212886779946, 3690174332220216738, 3464349035429631898, 4188767069893792330, 9, 2331, 3490957895946736786, 2323, 3985693828773534378, 2323, 4148025974396557850, 2323, 3688456459769256002, 2323, 4003708837243983802, 4607479075186735458, 4156830348711565682, 4608722597042993234, 4346166551443937490, 2323, 3850585840540161778, 2323, 4183852633729381946, 4003708417280579306, 0, 2331, 5, 2347, 5, 2331, 3351671908167849570, 2331, 3387977704514000546, 3717433861886449066, 5, 3690588426010105378, 5, 2331, 3536354514435052738, 3789448510688989510, 5, 2347, 4094361010666740146, 2347, 5, 2331, 4022075105009178498, 2347, 4031381371208472474, 4609382668630255442, 4256499221881952378, 4608487480935725002, 5, 2347, 4346202337170273778, 2347, 4319523786773763618, 3932609596664845946, 4329578564727871634, 5, 4239956310038157074, 5, 4598683404367360590, 4327967195742352546, 4608522529207161318, 4373786284183786546, 4607848544455023654, 4608548580587035274, 5, 0, 4526124842370771962, 17, 4607453870465002274, 4363996334073125522, 4156830008320133386, 17, 2323, 4120802091886074026, 4607312386265123442, 17, 21, 4481089744281385370, 4354988100227491730, 17, 4607304440676353746, 4246902727093721002, 21, 17, 4481089528665909610, 17, 17, 21, 17, 3994700942163429178, 0, 4607744369020992162, 4607226198752516738, 4607990831256337026, 4607490150103136882, 2339, 4382011187899521154, 4607736174257002522, 4391291108819712130, 21, 4607349069504190818, 21, 21, 2347, 4526126238813271906, 4607894169356101274, 4607393479499634530, 21, 4571162045223557810, 21, 21, 4607331296045639978, 4373003747749554458, 4607577715356485914, 4607191194429856050, 21, 21, 21, 21, 4607287918112224906, 21, 4607215999724938394, 4120801508785858002, 0, 21, 21, 21, 21, 4607410677387760858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_2_6_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_6.r T5_11.l suffix2944 = some suffix2978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_6.r T5_11.l ([0, 4367925511603624354, 3746991175780491822, 0, 17, 3656339806037743458, 17, 3444847430838202374, 17, 4206042182907335510, 3363157522722750470, 4179089769917376738, 4609735682926664154, 4609867967591873202, 4161322083079656014, 2343, 4609754292868986506, 21, 4133834259296235526, 4609639124634460766, 4609797754536702966, 4610805529172964278, 4610061054327693374, 21, 0, 21, 4213453455293605658, 4608716126150993890, 4608901045707565218, 21, 21, 21, 4492660710745220658, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2978
  | decide +kernel

theorem ok_root_2_6_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_6.r T5_11.r suffix2978 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_6.r T5_11.r ([0, 5, 0, 5, 5, 3424806679500297578, 5, 5, 5, 5, 3708612380863763222, 5, 5, 4293446994799630818, 5, 5, 2343, 4040634860857997306, 4293456392112576490, 5, 5, 5, 4608497020058129626, 5, 4509690524008977914, 5, 5, 3952097193527088682, 5, 4609103452948230734, 5, 5, 4609041616630479354, 0, 4608210870844488362, 5, 21, 5, 4608000159908567154, 4364524597585238210, 4608220147898374410, 4346738897318033706, 21, 21, 21, 4607648608962230186, 21, 5, 21, 21, 4580424700400408922, 21, 4544624601657293234, 21, 4553966053314696890, 4609024999033206450, 5, 4608558145924297762, 5, 21, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_2_6_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_2.v).add T4_6.v).add T5_11.v) T1_9 T2_2 T3_2 T4_6 T5_11 suffix908 = some suffix3039 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_2 T3_2 T4_6 T5_11 suffix909 = some suffix3039
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1698)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1507)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix940)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix938)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix930)
            · exact ok_root_2_6_11_b0
            · exact ok_root_2_6_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix939)
            · exact ok_root_2_6_11_b2
            · exact ok_root_2_6_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1496)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1283)
            · exact ok_root_2_6_11_b4
            · exact ok_root_2_6_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1501)
            · exact ok_root_2_6_11_b6
            · exact ok_root_2_6_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1515)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1514)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1511)
            · exact ok_root_2_6_11_b8
            · exact ok_root_2_6_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1514)
            · exact ok_root_2_6_11_b10
            · exact ok_root_2_6_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1691)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1602)
            · exact ok_root_2_6_11_b12
            · exact ok_root_2_6_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1694)
            · exact ok_root_2_6_11_b14
            · exact ok_root_2_6_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2582)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1716)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1714)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1709)
            · exact ok_root_2_6_11_b16
            · exact ok_root_2_6_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1715)
            · exact ok_root_2_6_11_b18
            · exact ok_root_2_6_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2464)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2158)
            · exact ok_root_2_6_11_b20
            · exact ok_root_2_6_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2532)
            · exact ok_root_2_6_11_b22
            · exact ok_root_2_6_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2590)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2588)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2585)
            · exact ok_root_2_6_11_b24
            · exact ok_root_2_6_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2589)
            · exact ok_root_2_6_11_b26
            · exact ok_root_2_6_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2944)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2756)
            · exact ok_root_2_6_11_b28
            · exact ok_root_2_6_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2978)
            · exact ok_root_2_6_11_b30
            · exact ok_root_2_6_11_b31

theorem ok_root_2_6 : run_root_2 T4_6 suffix888 = some suffix3039 := by
  have h12 : allH [] run_root_2_6 suffix3039 = some suffix3039 := rfl
  have h11 := prepend (f := run_root_2_6) ok_root_2_6_11 h12
  have h10 := prepend (f := run_root_2_6) ok_root_2_6_10 h11
  have h9 := prepend (f := run_root_2_6) ok_root_2_6_9 h10
  have h8 := prepend (f := run_root_2_6) ok_root_2_6_8 h9
  have h7 := prepend (f := run_root_2_6) ok_root_2_6_7 h8
  have h6 := prepend (f := run_root_2_6) ok_root_2_6_6 h7
  have h5 := prepend (f := run_root_2_6) ok_root_2_6_5 h6
  have h4 := prepend (f := run_root_2_6) ok_root_2_6_4 h5
  have h3 := prepend (f := run_root_2_6) ok_root_2_6_3 h4
  have h2 := prepend (f := run_root_2_6) ok_root_2_6_2 h3
  have h1 := prepend (f := run_root_2_6) ok_root_2_6_1 h2
  have h0 := prepend (f := run_root_2_6) ok_root_2_6_0 h1
  exact h0

theorem ok_root_2_7 : run_root_2 T4_7 suffix3039 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 0, 0, 3425686088756537106, 3880383178187536290, 4610493671329338294, 4168463601004189090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_02
