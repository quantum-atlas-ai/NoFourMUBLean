import MUB6Joint.FirstArithmetic.Parts.Slab09_10.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_10_6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_10.r T3_2.r T4_10.l T5_6.l suffix2170 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_6.l.v) T1_9.r T2_10.r T3_2.r T4_10.l T5_6.l ([5250144496229178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_2_10_6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_10.r T3_2.r T4_10.l T5_6.r suffix2171 = some suffix2172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_6.r.v) T1_9.r T2_10.r T3_2.r T4_10.l T5_6.r ([6291983269566866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2172
  | decide +kernel

theorem ok_root_2_10_6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_2.r T4_10.r T5_6.l suffix2172 = some suffix2173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_2.r T4_10.r T5_6.l ([644022187664547134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2173
  | decide +kernel

theorem ok_root_2_10_6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_2.r T4_10.r T5_6.r suffix2173 = some suffix2173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_2.r T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2173
  | decide +kernel

theorem ok_root_2_10_6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_10.v).add T5_6.v) T1_9 T2_10 T3_2 T4_10 T5_6 suffix1821 = some suffix2173 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_10 T3_2 T4_10 T5_6 suffix1822 = some suffix2173
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1824)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
            · exact ok_root_2_10_6_b0
            · exact ok_root_2_10_6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
            · exact ok_root_2_10_6_b2
            · exact ok_root_2_10_6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1824)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1824)
            · exact ok_root_2_10_6_b4
            · exact ok_root_2_10_6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1824)
            · exact ok_root_2_10_6_b6
            · exact ok_root_2_10_6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1829)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1828)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1828)
            · exact ok_root_2_10_6_b8
            · exact ok_root_2_10_6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1829)
            · exact ok_root_2_10_6_b10
            · exact ok_root_2_10_6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2159)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2154)
            · exact ok_root_2_10_6_b12
            · exact ok_root_2_10_6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2169)
            · exact ok_root_2_10_6_b14
            · exact ok_root_2_10_6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
            · exact ok_root_2_10_6_b16
            · exact ok_root_2_10_6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
            · exact ok_root_2_10_6_b18
            · exact ok_root_2_10_6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
            · exact ok_root_2_10_6_b20
            · exact ok_root_2_10_6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
            · exact ok_root_2_10_6_b22
            · exact ok_root_2_10_6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
            · exact ok_root_2_10_6_b24
            · exact ok_root_2_10_6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2170)
            · exact ok_root_2_10_6_b26
            · exact ok_root_2_10_6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2172)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2171)
            · exact ok_root_2_10_6_b28
            · exact ok_root_2_10_6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2173)
            · exact ok_root_2_10_6_b30
            · exact ok_root_2_10_6_b31

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix2173 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([15740615408807666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix2174 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_2_10_9 : run_root_2_10 T5_9 suffix2174 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix2174 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix2174 = some suffix2174 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2174
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1053 = some suffix2174 := by
  have h12 : allH [] run_root_2_10 suffix2174 = some suffix2174 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix2174 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix28 = some suffix2176 := by
  have h12 : allH [] run_root_2 suffix2176 = some suffix2176 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add v.v) T1_9 T2_10 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix2176 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix2176 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix2177 = some suffix2219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([0, 0, 1, 2722076831295135750, 1, 3225351200065986566, 0, 1, 1, 1, 1, 1523105078182838454, 1022325833314682050, 0, 1, 2371411374177955846, 5, 5, 1, 0, 1, 5, 1, 5, 5, 1, 2092162718704734214, 1561098267096248502, 1, 1595605736618741766, 5, 843672527623098374, 420914068740633078, 1, 574800865085355102, 1, 2353678681634336774, 5365263167599786, 6327597306263258, 0, 701147477016835338, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2219
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix2219 = some suffix2441 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 0, 3036418709627858950, 3368699653263217294, 3472574377745473974, 2919532664416604166, 3422743660128077346, 3404729321229308702, 2269822010659238654, 1828470054462677886, 2224786005300152058, 0, 3323663681852897210, 1630310905842379082, 0, 2388379020279410950, 5, 0, 2613770365217755142, 5, 5, 5, 5, 5, 0, 1, 1, 3627097838640025606, 5, 1, 1, 1, 5, 1, 3074378230236770310, 3618645299451637766, 3398311621447864326, 1, 1, 1, 1, 1, 5, 3072086755206074374, 5, 1, 1, 1, 5, 2550738803672264710, 2109693662777061382, 2838322512469078022, 2388309638756937734, 1, 1, 1, 3036986185856012294, 0, 5, 5, 5, 5, 5, 5, 5, 5, 2723567749153337350, 5, 2957283857973375366, 5, 1, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1488557205937451238, 5, 1875408844645986950, 5, 1, 5, 5, 5, 0, 3896856084454830166, 5, 5, 5, 1, 5, 5, 4023476349581373446, 3618556530833486102, 4140103248855953822, 3618177869588460302, 3951427697962774534, 3843596109938872326, 4302242018181828614, 4059399129711767702, 3224795339718390126, 5, 5, 5, 3562785480166404102, 5, 5, 3215727379150270518, 2649108797674484270, 3269620349708194574, 2828962004994094086, 3518057802053980166, 3297680186702385158, 3832570680902119478, 3423375995304931662, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 2497354373877698566, 3108779939600527382, 2641082327584731646, 1792985502815613366, 5, 5, 5, 5, 1040902854635680238, 816755533284373478, 1594282065941829010, 1199046595069343218, 2162668322636312582, 1739914480902467766, 2368901493815136742, 1955572476767367894, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 2946082111393625834, 5, 5, 5, 2107691791933651058, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 2541941958897225734, 2173165380439110030, 2109499421786895754, 626008454825048474, 167749149381359850, 1459173908962130738, 617387840694647642, 1225971959360124386, 5, 0, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2441
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix2441 = some suffix2443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2443
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2176 = some suffix2443 := by
  have h12 : allH [] run_root_3 suffix2443 = some suffix2443 := rfl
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

theorem ok_root_4 : run_root T3_4 suffix2443 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2456 = some suffix2491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 3869317764115700034, 3662152181248440674, 3535330867976714810, 3976683013008972442, 3832567773376944770, 3788147417220356922, 0, 3823560565322652402, 0, 0, 3841575565085604074, 4319202737796339770, 3923062141506025466, 3932131523238557114, 3499302521845315946, 3895618752292108666, 3778525179118647554, 3706468121976764242, 3850907910158678570, 3396229886061312050, 0, 3680140749548025730, 3617231792282531018, 3715474921615202474, 3652425123874469450, 3680149819617180114, 3333566974138513218, 3888355045514441714, 0, 0, 3117989138410575410, 3197843876358388506, 2689068141861927822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2491
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2491 = some suffix2686 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 13, 3635244932810668458, 3536645127734090346, 0, 3644313704565561866, 0, 0, 3905781967982401322, 3797620810067982098, 3995717981907710934, 13, 3771148968646005686, 4031192264313821258, 0, 3878157837997291602, 3923167445933316130, 4085006761658873570, 4076043645864638066, 3923387348544026226, 3995418554269464050, 4012764449600059706, 4084769267029612802, 3949661621940082642, 3985690487628265306, 13, 3932218625820645482, 4058020348459431698, 4175043570018612866, 13, 3779404101301442738, 3887252998048274322, 3959293008372823850, 13, 3824616019662165698, 3815037074302065090, 3887077076053375394, 3967807618054756490, 4039856467413563426, 13, 13, 3815248180777940954, 3923308183471994738, 4111923055574381930, 0, 1, 1, 3886611691080660322, 4129849459083310258, 4120956797945115638, 5, 5, 3860565858153657458, 3769649681253004962, 3760801009081775626, 3887041986774955426, 3887174134177723626, 3464126761988518446, 13, 3599792280278718218, 3644819481008993362, 3833856316107641614, 3590481615336659354, 0, 5, 13, 13, 3707337710901967434, 3680061026683640162, 3815151423109183762, 13, 3572432032614602930, 3680536015698278498, 3482404028216769098, 3406225456326384002, 0, 5, 5, 5, 3563381119166445066, 5, 5, 0, 13, 0, 3442078332424427138, 3590741100475487658, 3154094882683875910, 13, 3334431746568483278, 3181370930768959242, 0, 3770665182875825786, 3734839512090538638, 1, 0, 4049127781496255978, 4057748176080033482, 4373122788777448874, 3923405146226161346, 3932728798872442418, 4004153074011281810, 4058003004693936034, 4139208767117981442, 3869546462634719474, 4094436173093353178, 4418712938223744482, 4608344629622445234, 0, 3958669413900604530, 4157091362761601766, 3707373651432043706, 3833698423786173374, 3751952362655184218, 3797173355811959914, 3387442882121036518, 3923361492639937542, 4022652091104228006, 1, 1, 3852180814145499142, 0, 3905808356445959834, 21, 4014229223001444358, 3407397317356576774, 3600241713097995254, 0, 3770674176000522138, 3761939458304063266, 3833464888479079010, 3833324365739456690, 3905619737303840834, 3698765918192900546, 3842705184450705410, 4140074700799719274, 9, 3563974588167428442, 9, 3852874999286437882, 0, 5, 3617903873227748554, 3459746186297079386, 3491522394068088210, 5, 5, 3599608094297945402, 3689979497219617818, 3073030797456831030, 3145414233148092598, 5, 5, 3154358772613248698, 3226795010384983506, 5, 5, 3583117569532932558, 0, 3690005009836431274, 3924376908111238922, 13, 4601289041423496722, 0, 3753196142200853578, 3807037027707237466, 3978525948973675190, 3235423867778363598, 1, 3609265672430228730, 3915853494551581454, 3406815148063518726, 1, 3352736483361420818, 3465793044345779410, 2596546206255542918, 2678112874554978438, 13, 2776935808098103758, 2813510623847780358, 3426234235364286470, 0, 0, 3108655395841568774, 2767313926893039622, 1705150690545152006, 0, 1, 1, 2362219671039275014, 2227674289328357382, 1, 2822700285802045446, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2686
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2686 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 3325758798897874034, 3046808300670584234, 0, 3501768620557361630, 3218384891128185782, 3354774003748020230, 0, 0, 2614657067359657990, 1660518426322403366, 0, 2596872118401056774, 2101986410019471366, 1, 0, 7479749650104750, 1106419613822074886, 222051703282484206, 762976411574477118, 1939040247339646982, 1, 0, 2489477765219385350, 1373411819781572354, 0, 0, 1631173002141508590, 879335781521613646, 1495202536291362506, 1270216571832345994, 0, 0, 0, 1813776368737337942, 2024231689196958926, 0, 0, 17, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2727 = some suffix2830 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2308613786667566810, 2057649021112021798, 2868756260856139782, 7977137002545350, 1975970694966960134, 1, 2561481689807740934, 3075365660113498770, 6627125677384622, 1290672074873233414, 0, 0, 1346574227786409474, 1152920479973687846, 0, 9006293845084154, 9, 17, 17, 17, 17, 1319553205043996618, 17, 17, 0, 603480615008242250, 153120609833200178, 9, 17, 8917443680791290, 2327373525656439362, 0, 563512508235278066, 1406622431049438250, 0, 2696393249257779206, 2605951837869708134, 0, 0, 152832113661519346, 458320424356059282, 17, 8417626661845506, 17, 8109574528739658, 0, 8329243983071762, 9, 7898553285782434, 9, 8372846855801482, 8258312657062794, 8065258502794154, 7959498960055366, 17, 17, 8329261300788138, 9, 8056488104741226, 13, 8144140006877698, 21, 7884861446089458, 7831912846273442, 836169794674940378, 7683169361890574, 8857190954146002, 8346342646205138, 5, 7889448529263726, 612488617479768626, 8988667239991970, 8021897469371810, 7977091389647426, 277494742781900970, 7392546575141778, 8214913131702298, 8082365509102258, 7806384607861242, 7664916363684762, 8707046402362058, 0, 8610275907431362, 7885143995452694, 8372550218304242, 7915587407244282, 9, 8979677395856130, 8302666523970598, 8267142824864634, 7673789145771022, 8240514434411298, 7814252091698074, 8865190848277386, 837333612715518618, 0, 1261016141671164138, 1720753031953651754, 2839865914613044306, 0, 7296064730979558, 0, 7445297329663126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2830
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2830 = some suffix2843 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 1125572260974676442, 2696032274410902518, 0, 0, 8231692831566474, 21, 21, 17, 8407605603568010, 1142308140323183610, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2843
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2843 = some suffix2843 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2843
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2843 = some suffix2843 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2843
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_10.v) T1_9 T2_10 L3 L4 L5 suffix0 = some suffix2843 := by
  have h12 : allH [] run_root suffix2843 = some suffix2843 := rfl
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


end MUB6Joint.Seed0Native.Slab09_10
