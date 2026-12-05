import MUB6Joint.FirstArithmetic.Parts.Slab04_03.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.r T4_0.r T5_11.l suffix944 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.r T4_0.r T5_11.l ([4754288120948934] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_0_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.r T4_0.r T5_11.r suffix945 = some suffix946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.r T4_0.r T5_11.r ([1927547455489510018] ++ tail) = some tail from by
      intro tail
      rfl) suffix946
  | decide +kernel

theorem ok_root_0_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_0.v).add T4_0.v).add T5_11.v) T1_4 T2_3 T3_0 T4_0 T5_11 suffix26 = some suffix946 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_4 T2_3 T3_0 T4_0 T5_11 suffix27 = some suffix946
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix134)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix29)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix29)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix28)
            · exact ok_root_0_0_11_b0
            · exact ok_root_0_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix29)
            · exact ok_root_0_0_11_b2
            · exact ok_root_0_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix73)
            · exact ok_root_0_0_11_b4
            · exact ok_root_0_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_0_0_11_b6
            · exact ok_root_0_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix81)
            · exact ok_root_0_0_11_b8
            · exact ok_root_0_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
            · exact ok_root_0_0_11_b10
            · exact ok_root_0_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix133)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix127)
            · exact ok_root_0_0_11_b12
            · exact ok_root_0_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix134)
            · exact ok_root_0_0_11_b14
            · exact ok_root_0_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix195)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix135)
            · exact ok_root_0_0_11_b16
            · exact ok_root_0_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
            · exact ok_root_0_0_11_b18
            · exact ok_root_0_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix193)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
            · exact ok_root_0_0_11_b20
            · exact ok_root_0_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix194)
            · exact ok_root_0_0_11_b22
            · exact ok_root_0_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix207)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix207)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix203)
            · exact ok_root_0_0_11_b24
            · exact ok_root_0_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix207)
            · exact ok_root_0_0_11_b26
            · exact ok_root_0_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix944)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix705)
            · exact ok_root_0_0_11_b28
            · exact ok_root_0_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix945)
            · exact ok_root_0_0_11_b30
            · exact ok_root_0_0_11_b31

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix946 := by
  have h12 : allH [] run_root_0_0 suffix946 = some suffix946 := rfl
  have h11 := prepend (f := run_root_0_0) ok_root_0_0_11 h12
  have h10 := prepend (f := run_root_0_0) ok_root_0_0_10 h11
  have h9 := prepend (f := run_root_0_0) ok_root_0_0_9 h10
  have h8 := prepend (f := run_root_0_0) ok_root_0_0_8 h9
  have h7 := prepend (f := run_root_0_0) ok_root_0_0_7 h8
  have h6 := prepend (f := run_root_0_0) ok_root_0_0_6 h7
  have h5 := prepend (f := run_root_0_0) ok_root_0_0_5 h6
  have h4 := prepend (f := run_root_0_0) ok_root_0_0_4 h5
  have h3 := prepend (f := run_root_0_0) ok_root_0_0_3 h4
  have h2 := prepend (f := run_root_0_0) ok_root_0_0_2 h3
  have h1 := prepend (f := run_root_0_0) ok_root_0_0_1 h2
  have h0 := prepend (f := run_root_0_0) ok_root_0_0_0 h1
  exact h0

theorem ok_root_0_1 : run_root_0 T4_1 suffix946 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([6389561636194850, 653214424925448950] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix948 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([431003627462795398, 906907367026333354, 1666339661398678346] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix951 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([2882309907394104414, 2973453283452136338, 810251514208477190, 2029798570929258502] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix955 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([2748981387454000122] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix956 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix956 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 0, 9, 0, 9, 9, 2164580246365211162, 2200679300459374962, 9, 2344768126026242026] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

noncomputable def run_root_0_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_0.v).add T4_11.v).add v.v) T1_4 T2_3 T3_0 T4_11 v

theorem ok_root_0_11_0 : run_root_0_11 T5_0 suffix966 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_0 ([0, 2191223010834545570, 1712464604455198718, 2883834287360028566, 2398239438069455258, 2315455025872108838, 3306650305646182054] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_1 : run_root_0_11 T5_1 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_2 : run_root_0_11 T5_2 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_3 : run_root_0_11 T5_3 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_4 : run_root_0_11 T5_4 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_5 : run_root_0_11 T5_5 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_6 : run_root_0_11 T5_6 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_7 : run_root_0_11 T5_7 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_8 : run_root_0_11 T5_8 suffix973 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_0_11_9 : run_root_0_11 T5_9 suffix973 = some suffix974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_9 ([1399888831657808986] ++ tail) = some tail from by
      intro tail
      rfl) suffix974
  | decide +kernel

theorem ok_root_0_11_10 : run_root_0_11 T5_10 suffix974 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_10 ([0, 1768607222567619998, 818607946522198014, 2228374675702947566, 1894787303482595962, 1242847714765445198, 2047724769039436626, 1165473525117746734, 0, 5, 2156387799173962346, 1876878715485428298, 5, 5, 0, 603394221638581318, 1427543787986631878, 8109667562340190, 2039355539930078966, 0, 1661088399840254890, 1336591775652911986, 1750869920033282802, 1823957420130931550, 332545088709544802, 2246380226388020058, 0, 1877446217470843426, 1525831178513291770, 2192548314438703594, 1922094859976448442, 1787286822821304034, 2165483131690293098, 1391515017651689978, 918250046732900786, 1544109253738895722, 1832964881461564898, 1229201220603032962, 1769685617412675082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_0_11_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_11.l T5_11.l suffix1014 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_11.l T5_11.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1237389191904046518, 1615150059717193054, 9, 9, 1787030441833819646, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_0_11_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_11.l T5_11.r suffix1044 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_11.l T5_11.r ([0, 9, 9, 1, 9, 9, 9, 1929952994802855286, 9, 9, 9, 5, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_0_11_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_11.r T5_11.l suffix1058 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.l T4_11.r T5_11.l ([0, 728179669182750718, 1150699404615602174, 1426637567352201214, 1777183232959401982, 944273124227030942, 1, 1245830069655387758, 1758280931482930678, 1876826263688314502, 2254248314416926190, 1335884290675711662, 1650018799607451646, 124961047471763454, 628580661776748542, 1, 989964136530403326, 1372078876923490302, 377074563504308222, 1, 512139214709739166, 1209158298853871126, 7093874280365686, 204038027283247102, 1399748125446790830, 1885208042691857934, 647203103870820182, 1069432447857725438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_0_11_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_11.r T5_11.r suffix1086 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.l T4_11.r T5_11.r ([0, 1, 1, 2198757972609273390, 9, 1, 1, 1, 1, 1739702814222024302, 1004556473142042622, 2280785319612190254, 2703331452098191078, 1694336870750130174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_0_11_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_11.l T5_11.l suffix1100 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_11.l T5_11.l ([0, 9, 9, 9, 9, 2183654909088784046, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_0_11_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_11.l T5_11.r suffix1110 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_11.l T5_11.r ([4609760009086143794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_0_11_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_11.r T5_11.l suffix1111 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_0.r T4_11.r T5_11.l ([0, 2048107417069166126, 2272965893795971070, 1714484889467755958, 1, 5, 2696598558827618294, 5, 1, 2327313272035876214, 2651022246533783118, 1984613116457000182, 2227121340283166718, 5, 3083855753405038414, 5, 2659888632055209614, 1715087257897017062, 1957871931878146046, 1318387981676977750, 1, 5, 2426496569760366590, 1867809192027364622, 1, 2030365959000169966, 0, 9, 9, 2102379310772919822, 1, 9, 9, 2426726127222398238, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1661316552256921302, 1, 9, 9, 2102713004272393670, 1, 9, 9, 9, 9, 9, 9, 9, 9, 1615555450130931022, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1966651837746519278, 1, 1218509045858573702, 1, 2336210451953622046, 1, 1741295583131344022, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1480575141929819494, 2046721499675938814, 700894001498168822, 1, 1994178596876328070, 2587848019647782910, 1372237766640803062, 1, 2399528745229622438, 2831873758770536318, 2092954212194327606, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2552519268671429522, 3502351542751764398, 2065783149735975930, 1, 5, 3592761858857115270, 5, 1, 1859149129167412510, 1, 1, 1, 5, 1, 1, 1, 2300528624073186290, 3029798573773791230, 1786753340990823494, 1, 5, 3318428837326364542, 5, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_0_11_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_11.r T5_11.r suffix1240 = some suffix1257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_0.r T4_11.r T5_11.r ([0, 1, 9, 1, 3380278917114089246, 1, 1, 1, 1, 1, 2704571924551364222, 1, 2289422877580996606, 1, 3182375182121045878, 3131427942095810558, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1257
  | decide +kernel

theorem ok_root_0_11_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_11.l T5_11.l suffix1257 = some suffix1263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_11.l T5_11.l ([0, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1263
  | decide +kernel

theorem ok_root_0_11_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_11.l T5_11.r suffix1263 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_11.l T5_11.r ([0, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_0_11_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_11.r T5_11.l suffix1267 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.l T4_11.r T5_11.l ([0, 9, 1929294614971124426, 2020879913473506122, 2398284320476367690, 1308863036358351950, 1631582789274816190, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_0_11_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_11.r T5_11.r suffix1275 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.l T4_11.r T5_11.r ([0, 2378770016309402514, 9, 2395922535409720958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_0_11_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_11.l T5_11.l suffix1279 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_11.l T5_11.l ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_0_11_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_11.l T5_11.r suffix1282 = some suffix1283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_11.l T5_11.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1283
  | decide +kernel

theorem ok_root_0_11_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_11.r T5_11.l suffix1283 = some suffix1364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_0.r T4_11.r T5_11.l ([0, 9, 9, 2308749470478638094, 2893126937373794102, 5, 9, 5, 3173044344772894166, 2444627064842902514, 9, 1966783856509983738, 0, 9, 9, 1875674475123661754, 2585074532160908854, 9, 9, 2290576905709034330, 3342339018670768126, 9, 9, 3055828683010152738, 4103245011089173106, 2264101145788054338, 3064051770874375254, 1290549571419757574, 1828469803478544350, 2660720691162127050, 3389075826180320258, 1894541493394217858, 2613331508161650686, 9, 9, 2271832912524433514, 3080470413754149258, 9, 9, 2695866168388122850, 3833240053780294234, 2705879407595101066, 3092700216349842526, 2354154456272083746, 0, 3110983613508753994, 9, 2543094706129083106, 3807339562737401734, 5, 4069814029332839322, 5, 3736064190121516454, 9, 9, 3245524864307566914, 4248340525449718378, 9, 5, 4429196697726032506, 2859028183338982002, 3646326070649580522, 2255092908262693634, 3244881722642456574, 2958177434848991794, 3917029956576164878, 2471410521010608818, 3434718461425622598, 9, 9, 2966591881279969562, 4050489824712649306, 3638326990555060322, 9, 3065894892577233170, 4285424308169988730, 9, 2561039654359242954, 3181154951847782850, 2813548504377465122, 3672821066768358002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1364
  | decide +kernel

theorem ok_root_0_11_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_11.r T5_11.r suffix1364 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_0.r T4_11.r T5_11.r ([0, 4004745042912784382, 9, 3036189708140343102, 3350684385437564486, 9, 3716923143887589374, 4148005434024742910, 3643683437404068570, 4103797829215275858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_0_11_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_11.l T5_11.l suffix1374 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_11.l T5_11.l ([0, 9, 9, 656714973604335110, 1174034541638708654, 9, 1417946198233591366, 1786708559805918678, 9, 9, 1273435598289423242, 1696188430371515274, 9, 9, 1868051228892089350, 2155766475257031658, 512334871947009558, 9, 9, 620747740647222170, 1210054473845742498, 9, 1489950955584457742, 1885726136007748610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_0_11_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_11.l T5_11.r suffix1398 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_11.l T5_11.r ([0, 9, 1, 1, 9, 2028979358507670514, 5, 9, 9, 9, 9, 1650914106363444262, 5, 2182567389012458582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_0_11_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_11.r T5_11.l suffix1412 = some suffix1485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.l T4_11.r T5_11.l ([0, 7391450281570238, 413731863778738174, 899438058558803966, 1, 7933548109131094, 421406402790977094, 6459589267099078, 720091523907755742, 0, 828203277023657982, 1, 7849105934933886, 1, 9, 1, 566845000349278206, 1, 9, 9, 7995344340909822, 1105064393842847742, 9, 9, 918566558270291846, 1966095995001679742, 467897242763849726, 1, 21, 1, 1134807987308560382, 1, 260617397336735742, 1, 1035456983745228286, 9, 7932866202889726, 547083692425564158, 9, 9, 315206705577598974, 1380935400388194302, 7951201258143406, 0, 21, 1, 1, 1, 21, 1, 7005278643055846, 5443168756314054, 21, 1, 7814716223389430, 798889997592850430, 7022742390742342, 1, 21, 1, 21, 6097971198996094, 7814033693236742, 330902192387280894, 21, 1, 233199493416620030, 21, 7373789418790102, 8777500399545910, 683427960789323390, 21, 7259363725463006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1485
  | decide +kernel

theorem ok_root_0_11_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_11.r T5_11.r suffix1485 = some suffix1500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.l T4_11.r T5_11.r ([0, 1, 1, 1, 1123052360713313982, 5, 212415176467193854, 1902764039343099518, 2370372427532844910, 1104782696047898622, 1, 5, 1362665760068476646, 5, 303572369844830206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1500
  | decide +kernel

theorem ok_root_0_11_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_11.l T5_11.l suffix1500 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_11.l T5_11.l ([0, 1904598626031255278, 2210297304191749750, 9, 9, 2300228585021164654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_0_11_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_11.l T5_11.r suffix1506 = some suffix1509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_11.l T5_11.r ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1509
  | decide +kernel

theorem ok_root_0_11_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_11.r T5_11.l suffix1509 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_0.r T4_11.r T5_11.l ([0, 1193065396391927806, 1588739086595903486, 683710219078868806, 1, 1895362635063369270, 2138397679914024958, 1498738185599983022, 1579595325688545278, 1553459361542577862, 0, 9, 9, 1143727724326559742, 1, 9, 9, 1724683013935079102, 1, 9, 9, 1832902230244597270, 2552091463032557174, 9, 9, 2328280202133642510, 2930785025942539790, 1724876097889926974, 9, 828422561900904446, 1, 9, 9, 1319552175151628222, 1, 9, 9, 1346574553949961878, 2030020793720565758, 9, 9, 1932042213509004710, 2552886680522084302, 1034947357172571622, 0, 1, 1, 1, 1, 1098199104795713198, 1, 1, 1, 917950403667041846, 1488644101193183230, 79704918893534902, 1, 1589127077527821622, 2056704257986514942, 926623107303611790, 1, 1, 1, 21, 1, 603075498435682278, 1, 1, 1, 224765183686352782, 1034061558950178814, 7690802994593286, 1, 1107540692680318534, 1597512580175622142, 377456391364812422, 1, 2165658120766889254, 2552922788311228350, 1768945658988862606, 0, 1553106424261778910, 1, 1, 1, 1859377389667097926, 1, 1, 1, 1994512333199645830, 2516576860218490878, 1444686297250667726, 1624191586215288830, 2255747276611787782, 2895318668538011646, 1796054797153999950, 2038962212936359934, 1175041232389283566, 1, 1, 1, 1562350602791427638, 1, 1116186591660875334, 1, 1643486365620378990, 2066313229701726206, 1044094388491263398, 1246064718746951678, 1985759714012568782, 2444984673546936318, 1481004892993625350, 1669776586893279230, 1134103664531337214, 1, 990790552503459470, 1534950882722901742, 8698319559892646, 0, 21, 1, 377859980717817854, 1, 21, 1, 8512713085386590, 673957903331209214, 21, 1, 504400986706558926, 1228313785863368702, 8266405887885046, 1, 8318778375847646, 421861546879250430, 21, 252084611973586942, 962636266088542206, 21, 1, 1751898451802619398, 2183961157488046078, 1174945342655831350, 0, 792419587055534078, 1, 1, 1, 693085352025399174, 1, 1193433879726268094, 1688028075584180222, 530956383646916318, 935421515557761022, 1652765642622770678, 2075645163196133374, 1098444880432078358, 1354577003223678974, 864688269835943798, 1408769405362999294, 35744713319555070, 701286768088494078, 13, 576343519359147942, 1115877092065865726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_0_11_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_11.r T5_11.r suffix1674 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_0.r T4_11.r T5_11.r ([0, 1, 1, 1, 2434619374433619670, 2857270849582555046, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2966474447531159542, 2479152899777642494, 1, 2074629797097426766, 1, 1254323798168989694, 1, 2687505567242989566, 2038336362836750334, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_0_11_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_11.l T5_11.l suffix1716 = some suffix1743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_11.l T5_11.l ([0, 9, 9, 1804645008954247298, 2137303896910993682, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1273506001394067554, 1750222795447851258, 9, 9, 9, 9, 9, 1885797900617012206, 2263404729427858778, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1743
  | decide +kernel

theorem ok_root_0_11_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_11.l T5_11.r suffix1743 = some suffix1768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_11.l T5_11.r ([0, 9, 5, 2425032483443988946, 5, 9, 9, 9, 9, 9, 9, 9, 5, 2119007301871065562, 5, 9, 9, 5, 9, 5, 2560096466123093714, 5, 9, 9, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1768
  | decide +kernel

theorem ok_root_0_11_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_11.r T5_11.l suffix1768 = some suffix1974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.l T4_11.r T5_11.l ([0, 584188115844000114, 1317147984428112418, 7032379073792570, 5558852497464306, 1507808153995356850, 0, 9, 9, 1452987020016601482, 2334019936008493818, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 323168453841611538, 1433572268511771838, 9, 9, 1472201414822263642, 1317257523273747542, 9, 9, 1930131086090970450, 2748276378070677178, 9, 9, 9, 9, 548150523661736834, 0, 447910248432765514, 968281802654932006, 6038207214488218, 472885673128442786, 971172229390506810, 1531645265439874870, 42656651291728866, 454871437366062558, 2323865367610128154, 2173017603131918010, 3134680682697848746, 1289634778158065602, 1954570147187628186, 6900008953162394, 4942031847439646, 21, 5003536868948914, 6711368332290878, 5611418170007242, 6917386818218858, 5258537306271102, 943095101203400258, 1684573891214702410, 13, 1004310390428522514, 1067, 1067, 537797523513477098, 1197965281267939546, 2190371538023216330, 2246016034637219218, 2614369176020653802, 1569913485240673730, 2018571402948171330, 7951140430489754, 502418359514560914, 21, 6380381581941194, 774143481170684466, 0, 9, 9, 7985887364950978, 528858212984684102, 9, 9, 594474034378292526, 250787701676715338, 9, 9, 944352941176120898, 2082143374827059162, 9, 9, 926549236029126482, 1475081564058982718, 468372445730835902, 1552247613673717230, 7897218268613662, 6879860223688462, 9, 9, 54041366708358750, 899374978300182526, 9, 9, 7986222117341314, 1415979533676312938, 9, 9, 1017654159620237722, 2128286750512740986, 7915965448292890, 0, 7101670779275970, 5834165668134022, 21, 1067, 1067, 7083993012316994, 5930905997438150, 6680501748590346, 1041042479014475802, 6178592692439002, 121622284279478418, 1067, 1067, 6706564062603394, 238909310824872354, 21, 7778445729180734, 6827247695617686, 21, 6961100803598450, 5, 21, 7444919105796234, 1067, 6934579698968874, 5530726732347978, 782302519270011326, 1704448460616365250, 1113843754826986802, 1660930584277066882, 0, 9, 9, 2371211170824589638, 2946570964239905782, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1488945448536494542, 2433450500075549994, 9, 9, 2363307210624754686, 9, 9, 9, 9, 9, 9, 9, 9, 9, 683170551684490206, 0, 1433723577830502958, 2207387027538703434, 1540344196064343274, 2010931997197263510, 2757186760969548882, 1068896824060445574, 1909824057189070050, 2882891873129591286, 2938163020711391238, 3360563686883193270, 2747563982201025126, 429693540137955998, 5, 5783060724470842, 5, 1052087489179435782, 578114040367150994, 6293594435380182, 1378803535151363522, 1965042385699696646, 5, 5, 2470008501778468870, 2946491714052813446, 1676636234018410502, 2342530037892248310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1974
  | decide +kernel

theorem ok_root_0_11_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_11.r T5_11.r suffix1974 = some suffix2081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.l T4_11.r T5_11.r ([0, 1910716429015972658, 5, 1225180009707076654, 0, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 2423848533674163042, 5, 9, 9, 2982677095836023926, 5, 9, 5, 9, 5, 9, 9, 9, 9, 5, 1675592524699270862, 2458971702495722846, 2568079402013292306, 2910884913454102602, 9, 2639424572805347466, 5, 5, 5, 2046835186825075570, 5, 0, 5, 5, 5, 1640283234992389430, 5, 806475503711026526, 5, 5, 5, 5, 2441775057643501946, 5, 1792720373830121882, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2595940467837237202, 5, 0, 5, 5, 5, 2982110685325948586, 5, 5, 5, 5, 3342337383512142986, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2081
  | decide +kernel

theorem ok_root_0_11_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.r T4_11.l T5_11.l suffix2081 = some suffix2089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_0.r T4_11.l T5_11.l ([0, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2089
  | decide +kernel

theorem ok_root_0_11_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.r T4_11.l T5_11.r suffix2089 = some suffix2093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_0.r T4_11.l T5_11.r ([0, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2093
  | decide +kernel

theorem ok_root_0_11_11_b30_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.l suffix2094 = some suffix2095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.l ([2093618852532927338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2095
  | decide +kernel

theorem ok_root_0_11_11_b30_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.r suffix2095 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.r ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2201968718358731546, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_0_11_11_b30_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.r T5_11.l.l suffix2128 = some suffix2159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.r T5_11.l.l ([0, 1589013463261255946, 1580024010509392282, 1246555191168211322, 1061775862560463402, 1832251651705018642, 1931383645533116818, 1543854158686198130, 1489740654442453514, 2075473329728296762, 1453514787026704386, 2102555856313784266, 2381840820111153066, 1778085577288063042, 1868069849180149842, 1345924593658894674, 1210913456098646538, 989955539871996338, 638622138416241290, 1625182782995044698, 1643311496085641722, 1318770908663388586, 1174646933025725026, 1616228867003914170, 1652389991478728578, 1201669037671585842, 971889111851890730, 1895495792295155698, 2084796672965089266, 1544012728786491490, 1525989731559544954] ++ tail) = some tail from by
      intro tail
      rfl) suffix2159
  | decide +kernel

theorem ok_root_0_11_11_b30_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.r T5_11.l.r suffix2159 = some suffix2192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.l T4_11.r.r T5_11.l.r ([0, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 1043, 2714250002176063314, 2869619640766913110, 1043, 2072020863089416946, 3102108904852027362, 9, 1043, 1043, 1051, 1067, 1043, 1043, 1051, 1063, 1043, 1043, 1051, 1067, 1043, 1043, 1051, 1071, 1043, 1043] ++ tail) = some tail from by
      intro tail
      rfl) suffix2192
  | decide +kernel

theorem ok_root_0_11_11_b30_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.l T5_11.l.l suffix2192 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.l T5_11.l.l ([2526184022984367002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_0_11_11_b30_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.l T5_11.l.r suffix2193 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.l T5_11.l.r ([2894748214514428942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_0_11_11_b30_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.r T5_11.l.l suffix2194 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.r T5_11.l.l ([0, 5, 2165614587552995722, 5, 1796073158004972010, 5, 5, 5, 5, 5, 2571044454618109938, 1985303747626014818, 2147398244093663354, 5, 2688155396673116186, 5, 2336619548062521490, 1841373015485454674, 1940575240669108706, 1571007526030285218, 1544012234856864314, 5, 2147749430651001290, 5, 1805256008579160602, 2093671587621378074, 2346040309286180906, 1796258099288348794, 1886356531444717730, 2246802624990943282, 2517176854645839946, 1985435517231044746, 2129603438730811570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_0_11_11_b30_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.r T5_11.l.r suffix2227 = some suffix2260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_0.r.r T4_11.r.r T5_11.l.r ([0, 2571061492501715674, 1063, 1043, 1043, 2751240361497074322, 3710259734046694630, 1047, 1047, 3345681155952408642, 9, 1043, 1043, 3462976725858654330, 3997888153352759578, 1047, 1047, 1063, 1063, 1047, 1063, 2499302416113998642, 3436014480080428630, 1047, 1047, 1071, 1063, 1051, 1043, 3211065177327835354, 3836044053243701650, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix2260
  | decide +kernel

theorem ok_root_0_11_11_b30_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.l T5_11.l.l suffix2260 = some suffix2261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.l T5_11.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2261
  | decide +kernel

theorem ok_root_0_11_11_b30_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.l T5_11.l.r suffix2261 = some suffix2262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.l T5_11.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2262
  | decide +kernel

theorem ok_root_0_11_11_b30_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.r T5_11.l.l suffix2262 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.r T5_11.l.l ([0, 9, 13, 2390496605167653986, 9, 9, 13, 2111326205201667442, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_0_11_11_b30_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.r T5_11.l.r suffix2271 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.l T4_11.r.r T5_11.l.r ([0, 9, 9, 13, 3517319448794510578, 9, 9, 3154969447447635186, 4283485572819932434, 9, 9, 9, 2253809718057174042, 3143520602539684898, 9, 9, 1051, 1043, 9, 9, 3697683078764818838, 9, 9, 3636520355983794326, 4571636646880997502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_0_11_11_b30_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.l T5_11.l.l suffix2296 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.l T5_11.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_0_11_11_b30_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.l T5_11.l.r suffix2297 = some suffix2298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.l T5_11.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2298
  | decide +kernel

theorem ok_root_0_11_11_b30_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.r T5_11.l.l suffix2298 = some suffix2299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.r T5_11.l.l ([2615948947356653458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2299
  | decide +kernel

theorem ok_root_0_11_11_b30_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.r T5_11.l.r suffix2299 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_0.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_0.r.r T4_11.r.r T5_11.l.r ([0, 9, 9, 3610571881147061570, 4338579407542486538, 9, 9, 3899422141153547714, 4456367562784777874, 9, 9, 4331050746483139286, 9, 9, 9, 1055, 1043, 3728486815041828314, 9, 3656667454265890162, 1055, 9, 9, 4105607200219267262, 4608610632922780190, 9, 9, 4214247375701737982, 4609278835344139062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_0_11_11_b30_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.l suffix2328 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.l ([1616544914769750778] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_0_11_11_b30_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.r suffix2329 = some suffix2361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_0.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_0.r.l T4_11.r.l T5_11.l.r ([0, 9, 9, 1067, 1067, 9, 9, 2211265458807151586, 2822830224094325950, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1175437330116283750, 1805112859742138246, 9, 1823955444478917830, 2426864609117073070, 9, 9, 2012940292765182410, 1067, 9, 9, 2517422306629978594, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2361
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_03
