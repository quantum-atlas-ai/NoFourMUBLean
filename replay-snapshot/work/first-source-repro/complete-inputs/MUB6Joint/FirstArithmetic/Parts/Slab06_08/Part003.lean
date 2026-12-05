import MUB6Joint.FirstArithmetic.Parts.Slab06_08.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_2_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.r T3_11.l T4_2.l T5_2.l suffix2056 = some suffix2459 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.r T2_8.r T3_11.l T4_2.l T5_2.l suffix2057 = some suffix2459
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2254)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2152)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2124)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2091)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2058)
            · exact ok_root_11_2_2_b24_b0
            · exact ok_root_11_2_2_b24_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2092)
            · exact ok_root_11_2_2_b24_b2
            · exact ok_root_11_2_2_b24_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2126)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2125)
            · exact ok_root_11_2_2_b24_b4
            · exact ok_root_11_2_2_b24_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2127)
            · exact ok_root_11_2_2_b24_b6
            · exact ok_root_11_2_2_b24_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2220)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2186)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2153)
            · exact ok_root_11_2_2_b24_b8
            · exact ok_root_11_2_2_b24_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2187)
            · exact ok_root_11_2_2_b24_b10
            · exact ok_root_11_2_2_b24_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2222)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2221)
            · exact ok_root_11_2_2_b24_b12
            · exact ok_root_11_2_2_b24_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2223)
            · exact ok_root_11_2_2_b24_b14
            · exact ok_root_11_2_2_b24_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2356)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2319)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2285)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2255)
            · exact ok_root_11_2_2_b24_b16
            · exact ok_root_11_2_2_b24_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2286)
            · exact ok_root_11_2_2_b24_b18
            · exact ok_root_11_2_2_b24_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2328)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2320)
            · exact ok_root_11_2_2_b24_b20
            · exact ok_root_11_2_2_b24_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
            · exact ok_root_11_2_2_b24_b22
            · exact ok_root_11_2_2_b24_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2423)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2389)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2357)
            · exact ok_root_11_2_2_b24_b24
            · exact ok_root_11_2_2_b24_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2390)
            · exact ok_root_11_2_2_b24_b26
            · exact ok_root_11_2_2_b24_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2425)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2424)
            · exact ok_root_11_2_2_b24_b28
            · exact ok_root_11_2_2_b24_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2426)
            · exact ok_root_11_2_2_b24_b30
            · exact ok_root_11_2_2_b24_b31

theorem ok_root_11_2_2_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.l suffix2460 = some suffix2487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.l ([0, 4607734152516125818, 4571793308534145030, 4607514447515878674, 4607444182446993630, 21, 21, 4608574067294340014, 4609830546740515286, 4608103699060213578, 4608270893765518474, 4609549389209809598, 4607346944269550858, 4608335443626636222, 4607214874852036798, 4257573299170447366, 4508109671666263498, 4264915309572534958, 5, 4607971380185950010, 21, 1675, 4609460681622336150, 4607725321266390986, 4608652333863229090, 4607716482534466898, 4609126799068910462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2487
  | decide +kernel

theorem ok_root_11_2_2_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.r suffix2487 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.r ([4609083437548310958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_11_2_2_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.l suffix2488 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.l ([0, 1, 3290352886439608326, 3636298397892259846, 1, 1, 3027784228779716614, 3072367509605019654, 5, 1, 1675, 3326840975086374918, 1675, 1675, 3317561380046893214, 1687, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_11_2_2_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.r suffix2505 = some suffix2506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2506
  | decide +kernel

theorem ok_root_11_2_2_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.l suffix2506 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.l ([4607356795926704966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_11_2_2_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.r suffix2507 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_11_2_2_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.l suffix2507 = some suffix2521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.l ([0, 1, 3941927943696437254, 1, 4571460622519971846, 2019779721150394374, 3251860953024245766, 1, 4048936530377437270, 3335154003808874950, 1659482328566067206, 1, 3868599443082859342, 1766909553485336582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2521
  | decide +kernel

theorem ok_root_11_2_2_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.r suffix2521 = some suffix2521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2521
  | decide +kernel

theorem ok_root_11_2_2_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.l suffix2521 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.l ([0, 21, 21, 4609207410758780690, 21, 9, 4608952581356693466, 4610050885780760130, 21, 4573636130063837650, 21, 9, 9, 21, 21, 1675, 4609979856266024482, 4608305854081608122, 9, 4608503740371429506, 4609707486209079018, 21, 21, 4609356806322096730, 21, 9, 4392981988753959634, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_11_2_2_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.r suffix2549 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.r ([4610182621210752306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

theorem ok_root_11_2_2_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.l suffix2550 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.l ([0, 1675, 4125293028815859926, 2935470317312577542, 3749861557474770950, 4125117424103805374, 2723484960289107974, 1, 4205251450736429034, 3953884250606396978, 3431728490269085702, 2688645808884565082, 3727461163967711426, 3593104175948932930, 2553539365311382946, 2553538034367399162, 1675, 3764353985058157270, 1675, 2256299511279718622, 1675, 3971510771048772342, 1687, 2076155723325903134, 1675, 4107006002282170034, 1679, 2616587781185217730, 1691, 3665082179948177354, 1679, 2454458417464444266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_11_2_2_b25_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.r suffix2582 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.r ([3728976613618536742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_11_2_2_b25_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.l suffix2583 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.l ([4005382802566186954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

theorem ok_root_11_2_2_b25_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.r suffix2584 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

theorem ok_root_11_2_2_b25_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.l suffix2584 = some suffix2611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.l ([0, 4005945838418904482, 3746041733657867290, 1895416240180121606, 1, 9, 2065915952699355526, 9, 9, 2399695938787501874, 2508502278050031002, 9, 1687, 3871908838357595250, 1687, 2012912140419068350, 3959744488669186026, 3691141039319078418, 1695776169724473950, 2129487228970201862, 1691, 9, 1687, 2382401067602384410, 9, 2335151071480145174, 2399756248719406906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2611
  | decide +kernel

theorem ok_root_11_2_2_b25_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.r suffix2611 = some suffix2612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.r ([2841100087260181570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2612
  | decide +kernel

theorem ok_root_11_2_2_b25_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.l suffix2612 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.l ([0, 4409030059376813522, 5, 4156828326342931150, 4077147564430848350, 4174843179157956242, 3877605561347462218, 4607654497708738498, 4608625370520049306, 1675, 4212862371036288042, 4607364492692187210, 4608353000622405418, 4589174018114983458, 4500661815553815666, 4165835499227719298, 3850583302649213986, 5, 5, 5, 4607381518370490434, 4590417071610197802, 4607205103235323394, 3807415259480274298, 4463073176815716554, 4156828222236079914, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_11_2_2_b25_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.r suffix2639 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.r.r ([4437664120530768878] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_11_2_2_b25_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.l suffix2640 = some suffix2671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.l ([0, 3009290074278318086, 2875592796884873222, 1767471121813516294, 3044677091447312390, 5, 1632020351627554822, 5, 1675, 3146371277069898134, 1675, 1886142222697336838, 1675, 3082995787303481950, 1687, 1759804221844091030, 2864875402705015014, 2713313427694023022, 1578126062934118510, 1687275822932553758, 2828266471392498054, 1406558569183907974, 5, 1675, 2875909008915190662, 1434494123103834158, 1759865167794925894, 1695, 2866585347670668254, 1226845265902694726, 1651458148575212094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2671
  | decide +kernel

theorem ok_root_11_2_2_b25_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.r suffix2671 = some suffix2672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.r.r ([3200396897516777782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2672
  | decide +kernel

theorem ok_root_11_2_2_b25_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.l suffix2672 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.l ([3868598636073129562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_11_2_2_b25_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.r suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_11_2_2_b25_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.l suffix2673 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.l ([0, 5, 1613496114688503814, 1687, 5, 1352683099871244374, 1768437981997166982, 5, 1577208287265288638, 5, 3071461141990118738, 1262329254499054246, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel

theorem ok_root_11_2_2_b25_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.r suffix2688 = some suffix2689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2689
  | decide +kernel

theorem ok_root_11_2_2_b25_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.l suffix2689 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.l ([0, 4608243852382554530, 21, 1675, 4420538126304532202, 4607989005955729962, 4608872046685776162, 4608068033387792698, 4609390406197032866, 21, 21, 4609066226233019114, 4610102923662977418, 9, 4608776255400135602, 4312566796380834306, 4608014879254030874, 4608941780202748186, 4608128829266536746, 3997006247658502066, 4607716095320148642, 4608660622802024866, 4607663035391019530, 4275895172563785818, 4608547162482084770, 21, 4608819570749344650, 4339666846521108978, 4608296722679131166, 4608459261237062750, 4465521525368380106] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_11_2_2_b25_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.r suffix2720 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.r.r ([3952445239875458986] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_11_2_2_b25_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.l suffix2721 = some suffix2754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.l ([0, 1675, 3399039048125707418, 1675, 2121032703393100214, 1675, 3511497096878216426, 1675, 1913735436459569726, 1675, 3818335607234455450, 1675, 2517508065548342602, 1675, 3746067224288458874, 1675, 2328357086849996290, 1675, 3110483216817337826, 1675, 2021443338346550206, 1675, 3164341694006834770, 1675, 1787212245701227502, 1675, 3453126223502248010, 1675, 2373084748205700682, 1675, 3547622650219428146, 1675, 2157035110870382306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2754
  | decide +kernel

theorem ok_root_11_2_2_b25_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.r suffix2754 = some suffix2755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.r.r ([2724084043853837810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2755
  | decide +kernel

theorem ok_root_11_2_2_b25_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.l suffix2755 = some suffix2756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.l ([4103630024844122674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2756
  | decide +kernel

theorem ok_root_11_2_2_b25_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.r suffix2756 = some suffix2757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.r.r ([3682027578278541498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2757
  | decide +kernel

theorem ok_root_11_2_2_b25_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.l suffix2757 = some suffix2790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.l ([0, 1687, 3529098525243602402, 1687, 1877249766211974014, 4147822360759195946, 5, 1687, 1975841242642117762, 1691, 3475354937405282602, 1687, 2211263719164008138, 3464924304383585090, 9, 1691, 2255543925663586282, 1699, 3227005343745701642, 1687, 1741750153993254122, 3526325183574448618, 5, 1699, 5, 1691, 3493210473664821762, 1691, 1994826564944000978, 3500460314035186790, 3362140548670732890, 1699, 2030266667598084314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2790
  | decide +kernel

theorem ok_root_11_2_2_b25_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.r suffix2790 = some suffix2791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.r.r ([2174557606062847786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2791
  | decide +kernel

theorem ok_root_11_2_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.r T3_11.l T4_2.l T5_2.r suffix2459 = some suffix2791 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.r T2_8.r T3_11.l T4_2.l T5_2.r suffix2460 = some suffix2791
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2612)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2521)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2506)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2488)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2487)
            · exact ok_root_11_2_2_b25_b0
            · exact ok_root_11_2_2_b25_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2505)
            · exact ok_root_11_2_2_b25_b2
            · exact ok_root_11_2_2_b25_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2507)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2507)
            · exact ok_root_11_2_2_b25_b4
            · exact ok_root_11_2_2_b25_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2521)
            · exact ok_root_11_2_2_b25_b6
            · exact ok_root_11_2_2_b25_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2583)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2550)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2549)
            · exact ok_root_11_2_2_b25_b8
            · exact ok_root_11_2_2_b25_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2582)
            · exact ok_root_11_2_2_b25_b10
            · exact ok_root_11_2_2_b25_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2584)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2584)
            · exact ok_root_11_2_2_b25_b12
            · exact ok_root_11_2_2_b25_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2611)
            · exact ok_root_11_2_2_b25_b14
            · exact ok_root_11_2_2_b25_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2689)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2672)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2640)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2639)
            · exact ok_root_11_2_2_b25_b16
            · exact ok_root_11_2_2_b25_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2671)
            · exact ok_root_11_2_2_b25_b18
            · exact ok_root_11_2_2_b25_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
            · exact ok_root_11_2_2_b25_b20
            · exact ok_root_11_2_2_b25_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2688)
            · exact ok_root_11_2_2_b25_b22
            · exact ok_root_11_2_2_b25_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2755)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2721)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2720)
            · exact ok_root_11_2_2_b25_b24
            · exact ok_root_11_2_2_b25_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2754)
            · exact ok_root_11_2_2_b25_b26
            · exact ok_root_11_2_2_b25_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2756)
            · exact ok_root_11_2_2_b25_b28
            · exact ok_root_11_2_2_b25_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2790)
            · exact ok_root_11_2_2_b25_b30
            · exact ok_root_11_2_2_b25_b31

theorem ok_root_11_2_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_11.l T4_2.r T5_2.l suffix2791 = some suffix2922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_11.l T4_2.r T5_2.l ([0, 1541387758135927814, 1452080707821076486, 13, 798909545432277462, 1452133801529988866, 0, 13, 440560624785080326, 13, 8039602251776182, 13, 657499155522188118, 13, 566864212543788338, 13, 655111017647158394, 7968641624170534, 7366237866001358, 8099959796646446, 618871113984951706, 7515796848673358, 13, 7840577829847902, 1078818817641289578, 71978427917595558, 7683240433972634, 8513611942478822, 13, 1679, 13, 8179437373375762, 8241121626588322, 13, 0, 13, 13, 13, 13, 13, 13, 7111433852642214, 13, 13, 13, 13, 13, 13, 1687, 13, 13, 13, 13, 13, 7840830171817522, 788648869915723226, 384340096283230830, 410381719202555642, 5923669426504898, 21, 609529663261841658, 0, 357495193472029954, 7497556860781038, 7137298988147866, 7875401785410350, 339269705415312938, 1687, 21, 7620460823168050, 826300579491117074, 1679, 7419074267977298, 8240628212786386, 727001484965443794, 1679, 7190375514195738, 7915301297251802, 375298039072695826, 1695, 6978720222594402, 7690426159211546, 5638243933980378, 1687, 21, 7444315658102018, 438665556514887914, 1679, 7216463539709698, 8011629222200746, 393400861311465882, 1695, 21, 7717131590272650, 7994148080518922, 168124122463283594, 0, 474148995415451410, 1687, 13, 7383129314886890, 13, 6205461940856258, 13, 21, 762801583247403362, 1687, 13, 7664762718463634, 13, 177896580905273618, 13, 13, 158523187848234938, 1687, 21, 21, 21, 5906008399013594, 21, 21, 492251354322119186, 1699, 21, 7453428953474866, 681178237989489258, 6372492396562914, 13, 21, 13, 7673210550413250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2922
  | decide +kernel

theorem ok_root_11_2_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_11.l T4_2.r T5_2.r suffix2922 = some suffix3041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_11.l T4_2.r T5_2.r ([0, 1, 1236725196735557638, 0, 1, 1391610379907187542, 1080862305897423870, 1, 693340920328429574, 161951726422704134, 1, 1, 1679, 1616789167216976830, 405321933444522750, 1679, 1391609383131890746, 27019822233887614, 1, 1, 1, 0, 1, 13, 801639506496382098, 1, 1, 13, 8495490906861838, 1, 1, 8064920024535542, 594472592803221806, 8108531608503102, 1687, 1202458421785248946, 8706571050067058, 1, 8909656930616786, 1071854298430879010, 8460503523771698, 324256993125581874, 1265509134048408230, 8434132407977106, 746200912874672134, 1, 7259545533297174, 962931764546761174, 0, 261030094216155142, 1071853084897333606, 8688172597543310, 1687, 756601316930351526, 8362965974442702, 1, 1679, 1472673631383184434, 171134478128079726, 828659310323860366, 1679, 1202457863917712562, 8750079454700642, 549436322237809662, 8652086685577510, 882701471219069454, 8494400878289582, 351277368191816230, 1687, 495392083477967430, 8178024720524230, 8995193591673454, 1679, 1319550849066808522, 8925417610691626, 693551042430682138, 1695, 1778917627477509958, 8521123438888258, 378299261629043842, 1328558193989899498, 8705918408074674, 1, 0, 1687, 450356743889654190, 8099306304005022, 1, 7549970919338910, 450005277798822510, 7857636908074026, 8661706091197118, 1687, 963767315259979050, 8433651782550858, 288227749807559762, 1687, 747594798968870306, 8170009283626482, 45033601623069850, 1687, 377982220096238350, 7905586157888642, 8687639363793734, 888808711701656866, 431594823401599974, 7646333182625034, 8424022684955598, 1687, 1687, 8204730143237650, 63047502285477082, 1687, 351277619590633042, 7932300166375082, 8767104085153138, 621493640249390570, 8204892907448042, 8899139776738738] ++ tail) = some tail from by
      intro tail
      rfl) suffix3041
  | decide +kernel

theorem ok_root_11_2_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.r T3_11.r T4_2.l T5_2.l suffix3041 = some suffix3047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.r T3_11.r T4_2.l T5_2.l ([0, 2486136525535585442, 13, 2037012412437563490, 2098685481786918706, 1414561288044923586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3047
  | decide +kernel

theorem ok_root_11_2_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.r T3_11.r T4_2.l T5_2.r suffix3047 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.r T3_11.r T4_2.l T5_2.r ([0, 2829025599513686126, 2182190913654159154, 5, 1542292356223195514, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_11_2_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_11.r T4_2.r T5_2.l suffix3053 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_11.r T4_2.r T5_2.l ([0, 861722445108552598, 13, 13, 5523824576828858, 13, 6724060720154858, 21, 24220038985816354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_11_2_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_11.r T4_2.r T5_2.r suffix3062 = some suffix3092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_11.r T4_2.r T5_2.r ([0, 817556935199608838, 8232829837628626, 8082541746406786, 6679668476335022, 0, 6987574631044130, 5, 7585224144659578, 7761904138311722, 558443974675551778, 7923993322104442, 8820361243424026, 403349119033358658, 13, 6556184131327394, 21, 5, 7216087350655266, 440883891230734130, 7664294005843754, 8512300628915698, 6442833589910138, 21, 5, 206899329816852162, 7888542528005986, 8459815876785786, 7225299414227010, 7603038595319650] ++ tail) = some tail from by
      intro tail
      rfl) suffix3092
  | decide +kernel

theorem ok_root_11_2_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_11.v).add T4_2.v).add T5_2.v) T1_6 T2_8 T3_11 T4_2 T5_2 suffix1942 = some suffix3092 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_8 T3_11 T4_2 T5_2 suffix1943 = some suffix3092
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2027)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1957)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1955)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1954)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1953)
            · exact ok_root_11_2_2_b0
            · exact ok_root_11_2_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1955)
            · exact ok_root_11_2_2_b2
            · exact ok_root_11_2_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1956)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1956)
            · exact ok_root_11_2_2_b4
            · exact ok_root_11_2_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1957)
            · exact ok_root_11_2_2_b6
            · exact ok_root_11_2_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2023)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2014)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2005)
            · exact ok_root_11_2_2_b8
            · exact ok_root_11_2_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2020)
            · exact ok_root_11_2_2_b10
            · exact ok_root_11_2_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2025)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2024)
            · exact ok_root_11_2_2_b12
            · exact ok_root_11_2_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2026)
            · exact ok_root_11_2_2_b14
            · exact ok_root_11_2_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2056)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2053)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2051)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2043)
            · exact ok_root_11_2_2_b16
            · exact ok_root_11_2_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2052)
            · exact ok_root_11_2_2_b18
            · exact ok_root_11_2_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2055)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2054)
            · exact ok_root_11_2_2_b20
            · exact ok_root_11_2_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2056)
            · exact ok_root_11_2_2_b22
            · exact ok_root_11_2_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3041)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2791)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2459)
            · exact ok_root_11_2_2_b24
            · exact ok_root_11_2_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2922)
            · exact ok_root_11_2_2_b26
            · exact ok_root_11_2_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3047)
            · exact ok_root_11_2_2_b28
            · exact ok_root_11_2_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3062)
            · exact ok_root_11_2_2_b30
            · exact ok_root_11_2_2_b31

theorem ok_root_11_2_3 : run_root_11_2 T5_3 suffix3092 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_3 ([0, 4016150943757161022, 2318884387300077574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_4 : run_root_11_2 T5_4 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_5 : run_root_11_2 T5_5 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_6 : run_root_11_2 T5_6 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_7 : run_root_11_2 T5_7 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_8 : run_root_11_2 T5_8 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_9 : run_root_11_2 T5_9 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_10 : run_root_11_2 T5_10 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2_11 : run_root_11_2 T5_11 suffix3095 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix1934 = some suffix3095 := by
  have h12 : allH [] run_root_11_2 suffix3095 = some suffix3095 := rfl
  have h11 := prepend (f := run_root_11_2) ok_root_11_2_11 h12
  have h10 := prepend (f := run_root_11_2) ok_root_11_2_10 h11
  have h9 := prepend (f := run_root_11_2) ok_root_11_2_9 h10
  have h8 := prepend (f := run_root_11_2) ok_root_11_2_8 h9
  have h7 := prepend (f := run_root_11_2) ok_root_11_2_7 h8
  have h6 := prepend (f := run_root_11_2) ok_root_11_2_6 h7
  have h5 := prepend (f := run_root_11_2) ok_root_11_2_5 h6
  have h4 := prepend (f := run_root_11_2) ok_root_11_2_4 h5
  have h3 := prepend (f := run_root_11_2) ok_root_11_2_3 h4
  have h2 := prepend (f := run_root_11_2) ok_root_11_2_2 h3
  have h1 := prepend (f := run_root_11_2) ok_root_11_2_1 h2
  have h0 := prepend (f := run_root_11_2) ok_root_11_2_0 h1
  exact h0

theorem ok_root_11_3 : run_root_11 T4_3 suffix3095 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([0, 0, 7813819122714554, 8205099233633682, 7558912478496746, 7717216290932554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix3101 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix3101 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([0, 415725346173311082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix3103 = some suffix3108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([0, 0, 7516070630431466, 1173218298490264370, 2315633058574892246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3108
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix3108 = some suffix3108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3108
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix3108 = some suffix3108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3108
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix3108 = some suffix3109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3109
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix3109 = some suffix3114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([0, 3092301690657275198, 0, 2840092200169331718, 2668602686340374006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3114
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix3114 = some suffix3116 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([3289942277273721850, 2741101815405521586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3116
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix1894 = some suffix3116 := by
  have h12 : allH [] run_root_11 suffix3116 = some suffix3116 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_8.v) T1_6 T2_8 L3 L4 L5 suffix0 = some suffix3116 := by
  have h12 : allH [] run_root suffix3116 = some suffix3116 := rfl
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


end MUB6Joint.Seed0Native.Slab06_08
