import MUB6Joint.FirstArithmetic.Parts.Slab01_02.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_7_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_7.r.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.r T4_7.r T5_2.l suffix3308 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_7.r.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_11_7_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_7.r.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.r T4_7.r T5_2.r suffix3308 = some suffix3308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.r.v).add T4_7.r.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.r T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3308
  | decide +kernel

theorem ok_root_11_7_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_2.v).add T3_11.v).add T4_7.v).add T5_2.v) T1_1 T2_2 T3_11 T4_7 T5_2 suffix3005 = some suffix3308 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_2 T3_11 T4_7 T5_2 suffix3006 = some suffix3308
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3016)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3016)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3007)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3007)
            · exact ok_root_11_7_2_b0
            · exact ok_root_11_7_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3012)
            · exact ok_root_11_7_2_b2
            · exact ok_root_11_7_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3016)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3016)
            · exact ok_root_11_7_2_b4
            · exact ok_root_11_7_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3016)
            · exact ok_root_11_7_2_b6
            · exact ok_root_11_7_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3297)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3018)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3017)
            · exact ok_root_11_7_2_b8
            · exact ok_root_11_7_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3122)
            · exact ok_root_11_7_2_b10
            · exact ok_root_11_7_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3297)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3297)
            · exact ok_root_11_7_2_b12
            · exact ok_root_11_7_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3297)
            · exact ok_root_11_7_2_b14
            · exact ok_root_11_7_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
            · exact ok_root_11_7_2_b16
            · exact ok_root_11_7_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
            · exact ok_root_11_7_2_b18
            · exact ok_root_11_7_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
            · exact ok_root_11_7_2_b20
            · exact ok_root_11_7_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
            · exact ok_root_11_7_2_b22
            · exact ok_root_11_7_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3308)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3298)
            · exact ok_root_11_7_2_b24
            · exact ok_root_11_7_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3301)
            · exact ok_root_11_7_2_b26
            · exact ok_root_11_7_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3308)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3308)
            · exact ok_root_11_7_2_b28
            · exact ok_root_11_7_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3308)
            · exact ok_root_11_7_2_b30
            · exact ok_root_11_7_2_b31

theorem ok_root_11_7_3 : run_root_11_7 T5_3 suffix3308 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_3 ([0, 0, 1750707291356666426, 1940821913483876290, 2417683881617529514, 3038710021987768930, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_4 : run_root_11_7 T5_4 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_5 : run_root_11_7 T5_5 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_6 : run_root_11_7 T5_6 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_7 : run_root_11_7 T5_7 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_8 : run_root_11_7 T5_8 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_9 : run_root_11_7 T5_9 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_10 : run_root_11_7 T5_10 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7_11 : run_root_11_7 T5_11 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix3003 = some suffix3315 := by
  have h12 : allH [] run_root_11_7 suffix3315 = some suffix3315 := rfl
  have h11 := prepend (f := run_root_11_7) ok_root_11_7_11 h12
  have h10 := prepend (f := run_root_11_7) ok_root_11_7_10 h11
  have h9 := prepend (f := run_root_11_7) ok_root_11_7_9 h10
  have h8 := prepend (f := run_root_11_7) ok_root_11_7_8 h9
  have h7 := prepend (f := run_root_11_7) ok_root_11_7_7 h8
  have h6 := prepend (f := run_root_11_7) ok_root_11_7_6 h7
  have h5 := prepend (f := run_root_11_7) ok_root_11_7_5 h6
  have h4 := prepend (f := run_root_11_7) ok_root_11_7_4 h5
  have h3 := prepend (f := run_root_11_7) ok_root_11_7_3 h4
  have h2 := prepend (f := run_root_11_7) ok_root_11_7_2 h3
  have h1 := prepend (f := run_root_11_7) ok_root_11_7_1 h2
  have h0 := prepend (f := run_root_11_7) ok_root_11_7_0 h1
  exact h0

noncomputable def run_root_11_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_2.v).add T3_11.v).add T4_8.v).add v.v) T1_1 T2_2 T3_11 T4_8 v

theorem ok_root_11_8_0 : run_root_11_8 T5_0 suffix3315 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_11_8_1 : run_root_11_8 T5_1 suffix3315 = some suffix3317 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_1 ([0, 3071740825789103174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3317
  | decide +kernel

theorem ok_root_11_8_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.l T4_8.l T5_2.l suffix3318 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.l T4_8.l T5_2.l ([0, 1, 1948248370307026942, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_11_8_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.l T4_8.l T5_2.r suffix3322 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.l T4_8.l T5_2.r ([1084824153890123346] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_11_8_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.l T4_8.r T5_2.l suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_11_8_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.l T4_8.r T5_2.r suffix3323 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.l T4_8.r T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_11_8_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.r T4_8.l T5_2.l suffix3324 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_11_8_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.r T4_8.l T5_2.r suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.r T4_8.l T5_2.r ([2542970859461020830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_11_8_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.r T4_8.r T5_2.l suffix3325 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_11.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_11_8_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.r T4_8.r T5_2.r suffix3325 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_11.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_11_8_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.l T4_8.l T5_2.l suffix3325 = some suffix3448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.l T4_8.l T5_2.l ([0, 3216463303818432510, 0, 1, 1, 1, 1, 1, 3117855235961942014, 2559963710161620990, 1, 2415664018637721598, 1, 1, 1, 2830618447692984318, 2218745316027617278, 1, 9, 1, 1, 3397359234347020286, 2758543751346319358, 3253042019327176702, 2587213730297466878, 1, 2920638042192089086, 1, 1, 2433362177586302974, 2812455327853146110, 3679445935851228590, 0, 3679938637519507454, 3126568389482135550, 3544575793694461950, 2973191147114115070, 1, 3180949976726175742, 1, 17, 3787533260008267574, 3458770778853441110, 3689087025652621310, 3589726539069816830, 4094462560816975782, 367, 3995031765493755902, 379, 3833733298280755198, 3433414909840674814, 3752453206649663486, 3334124817696329726, 4409028749645688190, 4490093955329871518, 17, 379, 4112565453393420286, 4004171439314137086, 0, 2801825885934112766, 1, 3769632233693745150, 3108272445789286398, 2864876081921216510, 3198814754715963390, 3562353328885255486, 3841778235949707262, 3442158745953619966, 3351467169544867838, 3473876206766046454, 0, 9, 9, 9, 3451850789644991990, 2930163874888838694, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4013415359502088994, 0, 3906019461486701742, 367, 3986728012605586790, 379, 3789136977432276510, 3789567985423855558, 3860930688369479358, 3708274708058738686, 4409635370282126178, 395, 4553240384669572090, 391, 4320183501855714910, 4472852889985093422, 3780393660633668242, 3754022972860054106, 3852222555829852922, 3501610759681391154, 3663871815818513646, 9, 21, 4401661711010379826, 4301856841727056274, 4410326033912297546, 21, 4212404973170908154, 3949661895224409018, 4224901634786999382, 4383876009999618014, 3959931796487646950] ++ tail) = some tail from by
      intro tail
      rfl) suffix3448
  | decide +kernel

theorem ok_root_11_8_2_b9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.l suffix3449 = some suffix3482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.l ([0, 1507256848528543742, 818738990630469630, 1, 629517643401879550, 1, 1, 1, 1, 1876033074853748734, 1088563697342832638, 1704738173802786814, 881266391817617406, 1, 1777305898579148798, 1, 1633102929718714366, 1534757540474990438, 891209759784906414, 9, 9, 1, 9, 1, 9, 367, 873283614338170878, 1714352001684172782, 872879122833338030, 2398748899328364542, 1786818631880687614, 2272533974999388158, 1615607302244626430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3482
  | decide +kernel

theorem ok_root_11_8_2_b9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.r suffix3482 = some suffix3483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.r ([917977263264415742] ++ tail) = some tail from by
      intro tail
      rfl) suffix3483
  | decide +kernel

theorem ok_root_11_8_2_b9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.l suffix3483 = some suffix3484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.l ([1686777169182355286] ++ tail) = some tail from by
      intro tail
      rfl) suffix3484
  | decide +kernel

theorem ok_root_11_8_2_b9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.r suffix3484 = some suffix3485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.r ([1007473188752379646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3485
  | decide +kernel

theorem ok_root_11_8_2_b9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.l suffix3485 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.l ([2353722377601056766] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_11_8_2_b9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.r suffix3486 = some suffix3487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.r ([1849847783620788222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3487
  | decide +kernel

theorem ok_root_11_8_2_b9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.l suffix3487 = some suffix3488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.l ([2254344556194787326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3488
  | decide +kernel

theorem ok_root_11_8_2_b9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.r suffix3488 = some suffix3489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.r ([1741506644649107438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3489
  | decide +kernel

theorem ok_root_11_8_2_b9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.l suffix3489 = some suffix3522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.l ([0, 2388669462917201918, 1704844294885481918, 2199263423488335870, 1353414423850524422, 2695045629067182078, 2155115703877771022, 2586774700227674110, 1983847216900546558, 2901380609198792046, 2199642085882076098, 2864666043282890494, 2010183403248295046, 3117750736167903014, 5, 3099353862079930366, 2424601838180376118, 367, 387, 379, 379, 2893573009846362110, 2218702419045572606, 2767278929261801470, 2038409157694554110, 387, 387, 379, 387, 3599776049233338366, 387, 3459861244340256766, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix3522
  | decide +kernel

theorem ok_root_11_8_2_b9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.r suffix3522 = some suffix3554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.r ([0, 1254915731531766878, 953438688413490074, 881117391705087262, 13, 5, 5, 1497925131144535646, 1164958122293337390, 1731787041873599186, 5, 1470455487441935154, 5, 5, 1929760453844540606, 5, 809952600530099278, 431844063881206562, 404629071654689918, 287614646570433218, 1579631815419764310, 1174514982486809838, 1192467841987649446, 755882990696930726, 1570185538311297474, 1106693309289470242, 1160332210662906354, 13, 2083383994870668342, 5, 1867158809558916326, 1363187055022054290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3554
  | decide +kernel

theorem ok_root_11_8_2_b9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.l suffix3554 = some suffix3584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.l ([0, 2009883746568740862, 1024423321615507454, 1847547614738157566, 871063542551093246, 2460489364280369150, 1830557875349929982, 1695274110462754814, 2657131256110153566, 1703459782507109886, 13, 2954992572135178238, 2289124713915490190, 2117711039855714302, 2513522437671706310, 809033493380345646, 1874934103013773310, 862707132743429710, 2604956060269195262, 1849073486976274430, 9, 9, 379, 379, 2675145575927803454, 1424311757401754894, 3270428850958544894, 2451570864446423038, 3054018823131369470, 2226118409988349950] ++ tail) = some tail from by
      intro tail
      rfl) suffix3584
  | decide +kernel

theorem ok_root_11_8_2_b9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.r suffix3584 = some suffix3605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.r ([0, 13, 1182620736833986438, 13, 13, 1713420850738240918, 13, 13, 350278012611079222, 13, 13, 917651816471494654, 305655432683355758, 9, 13, 1042974737217370610, 13, 1515773043375349318, 962419996942670926, 1150735672022466438, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3605
  | decide +kernel

theorem ok_root_11_8_2_b9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.l suffix3605 = some suffix3606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.l ([2992688279163305982] ++ tail) = some tail from by
      intro tail
      rfl) suffix3606
  | decide +kernel

theorem ok_root_11_8_2_b9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.r suffix3606 = some suffix3607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.r ([2389769549206527334] ++ tail) = some tail from by
      intro tail
      rfl) suffix3607
  | decide +kernel

theorem ok_root_11_8_2_b9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.l suffix3607 = some suffix3608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.l ([2848001834126950398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3608
  | decide +kernel

theorem ok_root_11_8_2_b9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.r suffix3608 = some suffix3609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.r ([2254398342463233934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3609
  | decide +kernel

theorem ok_root_11_8_2_b9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.l suffix3609 = some suffix3632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.l ([0, 9, 9, 9, 9, 9, 9, 2147132345451752614, 1463087446976687018, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3632
  | decide +kernel

theorem ok_root_11_8_2_b9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.r suffix3632 = some suffix3633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.l T5_2.r.r ([1769086463608777514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3633
  | decide +kernel

theorem ok_root_11_8_2_b9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.l suffix3633 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_11_8_2_b9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.r suffix3634 = some suffix3635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.l T4_8.l.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3635
  | decide +kernel

theorem ok_root_11_8_2_b9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.l suffix3635 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_11_8_2_b9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.r suffix3636 = some suffix3637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3637
  | decide +kernel

theorem ok_root_11_8_2_b9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.l suffix3637 = some suffix3638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3638
  | decide +kernel

theorem ok_root_11_8_2_b9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.r suffix3638 = some suffix3639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.l T3_11.l.r T4_8.l.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3639
  | decide +kernel

theorem ok_root_11_8_2_b9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.l suffix3639 = some suffix3672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.l ([0, 367, 367, 379, 387, 3236400034288873470, 2399677135419564014, 3074068454947508190, 2201092502081637926, 367, 367, 387, 387, 4338796369219149822, 367, 4185296110100328446, 387, 367, 2129567080262723530, 2678139218344450234, 9, 3272780459836861654, 2543695325955361666, 9, 9, 367, 367, 383, 383, 4276431733901446166, 367, 4204119336013618182, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix3672
  | decide +kernel

theorem ok_root_11_8_2_b9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.r suffix3672 = some suffix3705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.l T5_2.r.r ([0, 882704835773893050, 495395663376234730, 774337115476191570, 252201540785686674, 1454608477158055574, 909726347797298334, 1427076817668500742, 675539450189364302, 387, 882344884366218914, 387, 819030606499423826, 387, 1445065400491449002, 387, 945544811870493402, 1427490165322319618, 17, 9, 9, 1904607215967169178, 17, 9, 9, 387, 1161928270814110686, 387, 927741381779424046, 399, 1589769650996070466, 399, 1409537953643513762] ++ tail) = some tail from by
      intro tail
      rfl) suffix3705
  | decide +kernel

theorem ok_root_11_8_2_b9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.l suffix3705 = some suffix3734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.l ([0, 2712660791079545742, 9, 9, 9, 9, 9, 9, 9, 379, 379, 2991100754921175882, 1785522611962218762, 3896718712973357054, 379, 9, 9, 9, 9, 9, 9, 3748400516811585506, 383, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3734
  | decide +kernel

theorem ok_root_11_8_2_b9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.r suffix3734 = some suffix3761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.l T4_8.l.r T5_2.r.r ([0, 9, 9, 9, 9, 9, 9, 9, 387, 13, 935310557205391250, 2759228510128454170, 864119378487892586, 9, 9, 9, 9, 9, 9, 1552887847268193362, 837414353805992838, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3761
  | decide +kernel

theorem ok_root_11_8_2_b9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.l suffix3761 = some suffix3781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.l ([0, 3209176118239588350, 2714343783239991294, 9, 9, 9, 3807547698409648126, 3308299819218780158, 3744277607124193278, 3209036140976611326, 3199949536630800382, 9, 9, 9, 9, 21, 3853977727893008382, 4123045463469682470, 3425753786031713806, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3781
  | decide +kernel

theorem ok_root_11_8_2_b9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.r suffix3781 = some suffix3807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.l T5_2.r.r ([0, 2093450348508667902, 1445407790045601638, 9, 9, 9, 9, 2579298157976362694, 5, 2471282444226101246, 1724094706326969782, 5, 5, 2732103602209685502, 5, 9, 17, 9, 9, 2886391221768199742, 2040128964907179182, 9, 9, 3066015791109046270, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3807
  | decide +kernel

theorem ok_root_11_8_2_b9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.l suffix3807 = some suffix3820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.l ([0, 9, 9, 3617948367924785150, 3055694117206257662, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3820
  | decide +kernel

theorem ok_root_11_8_2_b9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.r suffix3820 = some suffix3838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_11.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_2.r.r T3_11.l.r T4_8.l.r T5_2.r.r ([0, 9, 9, 9, 9, 2263941239643176958, 1346012801763737326, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3838
  | decide +kernel

theorem ok_root_11_8_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_11.l T4_8.l T5_2.r suffix3448 = some suffix3838 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_1.l T2_2.r T3_11.l T4_8.l T5_2.r suffix3449 = some suffix3838
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3609)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3489)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3485)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3483)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3482)
            · exact ok_root_11_8_2_b9_b0
            · exact ok_root_11_8_2_b9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3484)
            · exact ok_root_11_8_2_b9_b2
            · exact ok_root_11_8_2_b9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3487)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3486)
            · exact ok_root_11_8_2_b9_b4
            · exact ok_root_11_8_2_b9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3488)
            · exact ok_root_11_8_2_b9_b6
            · exact ok_root_11_8_2_b9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3605)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3554)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3522)
            · exact ok_root_11_8_2_b9_b8
            · exact ok_root_11_8_2_b9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3584)
            · exact ok_root_11_8_2_b9_b10
            · exact ok_root_11_8_2_b9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3607)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3606)
            · exact ok_root_11_8_2_b9_b12
            · exact ok_root_11_8_2_b9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3608)
            · exact ok_root_11_8_2_b9_b14
            · exact ok_root_11_8_2_b9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3639)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3635)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3633)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3632)
            · exact ok_root_11_8_2_b9_b16
            · exact ok_root_11_8_2_b9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3634)
            · exact ok_root_11_8_2_b9_b18
            · exact ok_root_11_8_2_b9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3637)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3636)
            · exact ok_root_11_8_2_b9_b20
            · exact ok_root_11_8_2_b9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3638)
            · exact ok_root_11_8_2_b9_b22
            · exact ok_root_11_8_2_b9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3761)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3705)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3672)
            · exact ok_root_11_8_2_b9_b24
            · exact ok_root_11_8_2_b9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3734)
            · exact ok_root_11_8_2_b9_b26
            · exact ok_root_11_8_2_b9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3807)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3781)
            · exact ok_root_11_8_2_b9_b28
            · exact ok_root_11_8_2_b9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3820)
            · exact ok_root_11_8_2_b9_b30
            · exact ok_root_11_8_2_b9_b31

theorem ok_root_11_8_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.l T4_8.r T5_2.l suffix3838 = some suffix3839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.l T4_8.r T5_2.l ([3306564316105067314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3839
  | decide +kernel

theorem ok_root_11_8_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_11.l T4_8.r T5_2.r suffix3839 = some suffix3848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_11.l T4_8.r T5_2.r ([0, 2243188168039944062, 1497108222548725118, 2721347311146283006, 2100792521659178966, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3848
  | decide +kernel

theorem ok_root_11_8_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.r T4_8.l T5_2.l suffix3848 = some suffix3849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.r T4_8.l T5_2.l ([3582350699412434942] ++ tail) = some tail from by
      intro tail
      rfl) suffix3849
  | decide +kernel

theorem ok_root_11_8_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_11.r T4_8.l T5_2.r suffix3849 = some suffix3850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_11.r T4_8.l T5_2.r ([3290471924048280742] ++ tail) = some tail from by
      intro tail
      rfl) suffix3850
  | decide +kernel

theorem ok_root_11_8_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.r T4_8.r T5_2.l suffix3850 = some suffix3850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_11.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3850
  | decide +kernel

theorem ok_root_11_8_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_11.r T4_8.r T5_2.r suffix3850 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_11.r T4_8.r T5_2.r ([3010765301338352330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.l T4_8.l T5_2.l suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.l T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.l T4_8.l T5_2.r suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.l T4_8.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.l T4_8.r T5_2.l suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.l T4_8.r T5_2.r suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.l.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.r T4_8.l T5_2.l suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.r T4_8.l T5_2.r suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.r T4_8.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.r T4_8.r T5_2.l suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.l T3_11.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.r T4_8.r T5_2.r suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.l.v).add T3_11.r.v).add T4_8.r.v).add T5_2.r.v) T1_1.r T2_2.l T3_11.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_11_8_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.l T4_8.l T5_2.l suffix3851 = some suffix3855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.l.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.l T4_8.l T5_2.l ([0, 9, 4285316165426738786, 3735341458295568266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3855
  | decide +kernel

theorem ok_root_11_8_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.l T4_8.l T5_2.r suffix3855 = some suffix3894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.l.v).add T5_2.r.v) T1_1.r T2_2.r T3_11.l T4_8.l T5_2.r ([0, 9, 9, 9, 0, 2948732916885903074, 9, 9, 9, 9, 9, 9, 9, 3700437921686352938, 2976225805706531406, 3335365396524954818, 2714603954544472862, 4042649173205858570, 3318252378111653810, 9, 9, 3380708925568447462, 2930934551179948646, 9, 9, 9, 9, 9, 2958133247380759682, 3119105718237722282, 9, 3637590407818676642, 3138056840523147450, 9, 9, 3691831644290511622, 3246283960479847078, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3894
  | decide +kernel

theorem ok_root_11_8_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.l T4_8.r T5_2.l suffix3894 = some suffix3895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_2.r.v).add T3_11.l.v).add T4_8.r.v).add T5_2.l.v) T1_1.r T2_2.r T3_11.l T4_8.r T5_2.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3895
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_02
