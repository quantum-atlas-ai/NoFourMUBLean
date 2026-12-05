import MUB6Joint.FirstArithmetic.Parts.Slab02_10.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_0_11_b7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_10.l.r T3_7.r.r T4_0.r.r T5_11.r.r suffix2790 = some suffix2822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_10.l.r T3_7.r.r T4_0.r.r T5_11.r.r ([0, 1052709175412399222, 1706078162967862218, 1318575416251784066, 1760112639771417370, 710449149614497270, 1372768170514849038, 1070868889476275350, 1516883332976090118, 674274676683316654, 1426766832143965366, 1088830151120133190, 1570917350562077634, 350059878636592878, 1106985260802907606, 1336704052007804054, 1579454418753952370, 2066216642735512090, 1678757850614078002, 2021224695612840442, 1219201941704285238, 1723908212731681690, 1417540499169876850, 1777995363030932234, 1264043969386445690, 1822934117495347970, 1453520583139531514, 1850052605292583578, 899331898969431334, 1480643318315490390, 1210326452059249678, 1606823298480479122] ++ tail) = some tail from by
      intro tail
      rfl) suffix2822
  | decide +kernel

theorem ok_root_7_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.l T3_7.r T4_0.r T5_11.r suffix1997 = some suffix2822 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.l T2_10.l T3_7.r T4_0.r T5_11.r suffix1998 = some suffix2822
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2391)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2227)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2128)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2064)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2031)
            · exact ok_root_7_0_11_b7_b0
            · exact ok_root_7_0_11_b7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2095)
            · exact ok_root_7_0_11_b7_b2
            · exact ok_root_7_0_11_b7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2187)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2154)
            · exact ok_root_7_0_11_b7_b4
            · exact ok_root_7_0_11_b7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2198)
            · exact ok_root_7_0_11_b7_b6
            · exact ok_root_7_0_11_b7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2285)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2252)
            · exact ok_root_7_0_11_b7_b8
            · exact ok_root_7_0_11_b7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2298)
            · exact ok_root_7_0_11_b7_b10
            · exact ok_root_7_0_11_b7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2373)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2342)
            · exact ok_root_7_0_11_b7_b12
            · exact ok_root_7_0_11_b7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2374)
            · exact ok_root_7_0_11_b7_b14
            · exact ok_root_7_0_11_b7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2646)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2518)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2457)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2424)
            · exact ok_root_7_0_11_b7_b16
            · exact ok_root_7_0_11_b7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2485)
            · exact ok_root_7_0_11_b7_b18
            · exact ok_root_7_0_11_b7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2584)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2551)
            · exact ok_root_7_0_11_b7_b20
            · exact ok_root_7_0_11_b7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2613)
            · exact ok_root_7_0_11_b7_b22
            · exact ok_root_7_0_11_b7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2731)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2665)
            · exact ok_root_7_0_11_b7_b24
            · exact ok_root_7_0_11_b7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2704)
            · exact ok_root_7_0_11_b7_b26
            · exact ok_root_7_0_11_b7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2789)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2756)
            · exact ok_root_7_0_11_b7_b28
            · exact ok_root_7_0_11_b7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2790)
            · exact ok_root_7_0_11_b7_b30
            · exact ok_root_7_0_11_b7_b31

theorem ok_root_7_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.l T4_0.l T5_11.l suffix2822 = some suffix2822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2822
  | decide +kernel

theorem ok_root_7_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.l T4_0.l T5_11.r suffix2822 = some suffix2823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.l T4_0.l T5_11.r ([2792341727258221782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2823
  | decide +kernel

theorem ok_root_7_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.l T4_0.r T5_11.l suffix2823 = some suffix2823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2823
  | decide +kernel

theorem ok_root_7_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.l T4_0.r T5_11.r suffix2823 = some suffix2824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.l T4_0.r T5_11.r ([2091526210205538354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2824
  | decide +kernel

theorem ok_root_7_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.r T4_0.l T5_11.l suffix2824 = some suffix2824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2824
  | decide +kernel

theorem ok_root_7_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.r T4_0.l T5_11.r suffix2824 = some suffix2831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.r T4_0.l T5_11.r ([0, 2081133625394200350, 1433029768805318654, 2648121415587716382, 17, 17, 1963742114909802494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2831
  | decide +kernel

theorem ok_root_7_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.r T4_0.r T5_11.l suffix2831 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_10.r T3_7.r T4_0.r T5_11.l ([5100045266103226] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_7_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.r T4_0.r T5_11.r suffix2832 = some suffix2846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_10.r T3_7.r T4_0.r T5_11.r ([0, 4694033653251766, 1425072630215929470, 854346931479961270, 5693239963618950, 772271471067017214, 305005366935535614, 1215978036603333586, 1992121563668721014, 1543178107316903118, 148862977781379070, 1289833567904542718, 141874095611985542, 1016371926978797286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2846
  | decide +kernel

theorem ok_root_7_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.l T4_0.l T5_11.l suffix2846 = some suffix2846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2846
  | decide +kernel

theorem ok_root_7_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.l T4_0.l T5_11.r suffix2846 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.l T4_0.l T5_11.r ([3706469574111785206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_7_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.l T4_0.r T5_11.l suffix2847 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_7_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.l T4_0.r T5_11.r suffix2847 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.l T4_0.r T5_11.r ([0, 3681474591666233350, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_7_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.r T4_0.l T5_11.l suffix2850 = some suffix2851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.r T4_0.l T5_11.l ([2603088287931787274] ++ tail) = some tail from by
      intro tail
      rfl) suffix2851
  | decide +kernel

theorem ok_root_7_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.r T4_0.l T5_11.r suffix2851 = some suffix2919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.r T4_0.l T5_11.r ([0, 3742498507420210570, 3134513031010104362, 0, 3787534649823908550, 4265074446197739526, 17, 3724483903884784142, 4608068095241629942, 17, 3490297219845712082, 2738196508362401738, 0, 3368700210392495498, 21, 631, 619, 2945362192770816074, 3472995406927124642, 4427183565998438930, 619, 17, 3886613531755115986, 627, 619, 2648124317282793642, 3332671266468059482, 635, 619, 3994700473980248622, 3125505972357027618, 4192859005774067378, 3350686254850582178, 4608298218069534258, 3404728596662486034, 4607707867878294046, 17, 3544340252253828994, 3990196758462396786, 627, 17, 4368497075166570338, 17, 17, 0, 3395720915248158434, 627, 627, 17, 2900325359414737338, 627, 619, 17, 17, 3125504217325926370, 17, 17, 627, 17, 4129807089229726614, 17, 17, 627, 17, 3598381929388084090, 17, 3985693231816329138, 3278627343389510130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2919
  | decide +kernel

theorem ok_root_7_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.r T4_0.r T5_11.l suffix2919 = some suffix2920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.l T3_7.r T4_0.r T5_11.l ([1855491498407708298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2920
  | decide +kernel

theorem ok_root_7_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.r T4_0.r T5_11.r suffix2920 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.l T3_7.r T4_0.r T5_11.r ([0, 3242599805899325542, 0, 3852277357857742854, 1, 4097054077438726150, 4032157786637828102, 4609893053246947366, 3700192695768592606, 4016407124375507414, 3815843760565575686, 4213083374570332166, 3600602995564658830, 3907682750522364150, 3941386282070155270, 4609461551489171526, 3181882776996418326, 3628741117320893262, 3951189638950764550, 3745052795951853694, 5, 3887615722492313606, 4330097950703648774, 3370928468359377446, 3700508667922616894, 2362219827974140878, 2777464876522542506, 0, 2188757517527295410, 2747203983283495970, 1675347608054138050, 2361411205891355786, 13, 1792564591127800130, 13, 1416095332869085722, 17, 2305850790522693106, 1405131192308680330, 1910743036301653634, 1432152848797968674, 1468181766268389890, 283735460559678218, 717448070303849426, 3179549290437665374, 2820865933676532606, 2368901941210646306, 5, 2711174581315789922, 2442246725240382722, 1999606265098954794, 1631722349932050690, 0, 631, 631, 651, 651, 659, 659, 651, 5, 631, 627, 651, 631, 635, 619, 651, 631, 4329074803535179782, 4609990111176970622, 5, 5, 3325014644153652914, 5, 5, 5, 3653006810666156606, 4474318778020581878, 2911719859379590402, 3245821259086304594, 2819437199920125994, 627, 2263395318630455474, 659, 1469778357473875034, 0, 2498329789086045970, 5, 5, 5, 5, 5, 5, 5, 2255003313470707674, 2561586419575298034, 2165129138392799322, 2399500822028228690, 1858695599591791114, 2201245938746399162, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2561142535200183938, 5, 5, 5, 5, 5, 5, 5, 2504008526463165890, 0, 3262586647008076358, 3547104440543732390, 3414069086976950830, 4032525604298039918, 2794274047390803138, 3200503276995458298, 2918488289753818210, 3442202183622116522, 2875936189029684810, 4014458772827832662, 3064402141412311942, 3380436370606298014, 2434970827301656666, 1567260242181299170, 0, 627, 627, 651, 627, 627, 619, 635, 627, 2089676854056446042, 627, 1848359950587140378, 2335706672733165882, 1022324300379319630, 627, 997364639614622942, 1723375843515833374, 3053763945507415154, 3690182174974198874, 2578119132340500026, 2993338016258512434, 2152727987723790722, 627, 1920787375642909106, 627, 17, 3171889917107602946, 2695766137777977146, 1783432500301425210, 627, 1650228247319214690, 2146529508000274994, 1353386830929599282, 0, 1993653651859577018, 2363339903485352106, 1975911871835805962, 2255341533370783978, 1606379551233940170, 2012024248431811162, 1705687312521763442, 2003104992927423010, 1759246491660286354, 2156081777209252210, 2093167846203857290, 1318025918379203490, 1795776562306489106, 1507476066610977554, 1840931331530300074, 2344784923631671106, 2633463539506878290, 2453438361612851186, 1930533162849409426, 2255126278065625410, 5, 5, 9, 1678190743409138258, 2074894203409668578, 2048035350403619282, 2990424916026726178, 4608064771722630386, 2272183010637912122, 5, 2350886542967118306, 0, 3744163978240271142, 3191285431069463786, 2684460332156643090, 3343361461287540410, 2343976172699990010, 2714053652963661770, 17, 2883580788435032018, 9, 2506615228305905786, 1947650935555627506, 2335602025166805522] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_7_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.l T4_0.l T5_11.l suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_7_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.l T4_0.l T5_11.r suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_7_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.l T4_0.r T5_11.l suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_7_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.l T4_0.r T5_11.r suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_7_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.r T4_0.l T5_11.l suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_7_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.r T4_0.l T5_11.r suffix3133 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.r T4_0.l T5_11.r ([0, 2504007331359288758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_7_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.r T4_0.r T5_11.l suffix3135 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_10.r T3_7.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_7_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.r T4_0.r T5_11.r suffix3135 = some suffix3141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_10.r T3_7.r T4_0.r T5_11.r ([0, 2622238896126782210, 1215978758257184198, 1847760944332570622, 1669112677009464590, 2477970639710256526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3141
  | decide +kernel

theorem ok_root_7_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_7.v).add T4_0.v).add T5_11.v) T1_2 T2_10 T3_7 T4_0 T5_11 suffix1356 = some suffix3141 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_10 T3_7 T4_0 T5_11 suffix1357 = some suffix3141
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2846)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2822)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1636)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1427)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1361)
            · exact ok_root_7_0_11_b0
            · exact ok_root_7_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1435)
            · exact ok_root_7_0_11_b2
            · exact ok_root_7_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1984)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1644)
            · exact ok_root_7_0_11_b4
            · exact ok_root_7_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1997)
            · exact ok_root_7_0_11_b6
            · exact ok_root_7_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2824)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2823)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2822)
            · exact ok_root_7_0_11_b8
            · exact ok_root_7_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2823)
            · exact ok_root_7_0_11_b10
            · exact ok_root_7_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2824)
            · exact ok_root_7_0_11_b12
            · exact ok_root_7_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2832)
            · exact ok_root_7_0_11_b14
            · exact ok_root_7_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2850)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2847)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2846)
            · exact ok_root_7_0_11_b16
            · exact ok_root_7_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2847)
            · exact ok_root_7_0_11_b18
            · exact ok_root_7_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2919)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2851)
            · exact ok_root_7_0_11_b20
            · exact ok_root_7_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2920)
            · exact ok_root_7_0_11_b22
            · exact ok_root_7_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
            · exact ok_root_7_0_11_b24
            · exact ok_root_7_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
            · exact ok_root_7_0_11_b26
            · exact ok_root_7_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3135)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
            · exact ok_root_7_0_11_b28
            · exact ok_root_7_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3135)
            · exact ok_root_7_0_11_b30
            · exact ok_root_7_0_11_b31

theorem ok_root_7_0 : run_root_7 T4_0 suffix739 = some suffix3141 := by
  have h12 : allH [] run_root_7_0 suffix3141 = some suffix3141 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

theorem ok_root_7_1 : run_root_7 T4_1 suffix3141 = some suffix3219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 2481021607696901554, 0, 1985758380295199282, 17, 1751438829073472498, 1525960510325922942, 2309674853780691154, 2075197848411970146, 2120444122526390898, 1904016798831876970, 2228407565379705746, 1292037466441652578, 13, 1750937460327587278, 13, 0, 2543668752319256506, 2291212412545669546, 2381494828929128770, 2156082175936567970, 2390396599160281810, 5, 5, 1895124335585138866, 0, 2002950692007844794, 13, 13, 5826775031129722, 0, 700813657464741894, 0, 2282112180711555078, 2697247166914298342, 1192553757709689806, 1904895554291889602, 944507967457585098, 1616207515015117082, 2038936119186481686, 2453921816444924918, 2147403993532905242, 7356415099733978, 0, 215475455514900642, 1283188459338471858, 1062556084050336090, 21, 1089156009827507050, 161053658619435802, 999258964921162722, 836848568626060470, 1282494427335710434, 1922268889866049562, 1670208022586071066, 1025679503084493338, 1687809390700141114, 1498790079227763186, 1034545415581940082, 1669943813411445274, 710321718563969970, 1471565990918626154, 251961572061337666, 368315551824633206, 2579689002916536326, 970933574083909146, 0, 1939813385004709250, 2309349956944664306, 1651451161351297306, 2038918715113740650, 2093088887608973506, 1390145411343194754, 1858721730248317578, 5, 2128823453128595930, 1363981432808019706, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3219
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix3219 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([1364516616084051298, 180141609748571078] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix3221 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix3221 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix3221 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix3221 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix3221 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix3221 = some suffix3222 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3222
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix3222 = some suffix3232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([2615702974673310074, 0, 3708875844046807790, 13, 13, 0, 3609708815868547806, 3906111750297440262, 2983198973985132550, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3232
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix3232 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 0, 1423145533365913514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix3235 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([0, 3806541184715984894, 3171721848398475262, 2485995127610468906, 17, 0, 3341677513644464682, 17, 3260613140855442526, 17, 3179548494170229474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix739 = some suffix3246 := by
  have h12 : allH [] run_root_7 suffix3246 = some suffix3246 := rfl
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
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add v.v) T1_2 T2_10 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add T4_0.v).add v.v) T1_2 T2_10 T3_8 T4_0 v

theorem ok_root_8_0_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_0.l suffix3247 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_0.l ([0, 1, 3046889751574080998, 3054647493304118990, 0, 1, 1, 1, 1, 1, 1, 1, 2173041744380178430, 2714308589641248614, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3173525312300052478, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_8_0_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_0.r suffix3272 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.l T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_8_0_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_0.l suffix3272 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_0.l ([0, 2039424521685745662, 1652193931531656622, 1597591676578271230, 1255797484676980486, 0, 9, 1985794734890688094, 1859078346819682302, 2382075878513041406, 1679444175596035870, 2148099625070894758, 2589303738380328830, 9, 5, 5, 2174585236011335678, 2760703436742811566, 2030469843139960078, 2400037356267642046, 1759955432560427006, 9, 1715191772717522494, 2093740122599071198, 3147537913030385438, 2111112561884666882, 2489616888284322870, 2156175460323565446, 0, 1, 1, 1355096801379622902, 1886828995236863846, 1, 1, 1, 1, 1, 1, 1, 1822873199470755838, 2409070526351097854, 1769181685485673942, 2183811548798000502, 1, 1, 1444905254834413294, 1868507158807584382, 1, 1, 1462857514394590926, 1949588904931761734, 1, 1, 1, 1, 2714883726156095486, 1840852226180914470, 2273443604028464478, 1, 1642654586365812110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_8_0_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_0.r suffix3333 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.l T4_0.r T5_0.r ([3291010433024040958] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_0_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_0.l suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_0_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_0.r suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.r T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_0_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_0.l suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_0_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_0.r suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_8.r T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_8_0_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_0.l suffix3334 = some suffix3340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_0.l ([0, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3340
  | decide +kernel

theorem ok_root_8_0_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_0.r suffix3340 = some suffix3341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.l T4_0.l T5_0.r ([3010911443720572414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3341
  | decide +kernel

theorem ok_root_8_0_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_0.l suffix3341 = some suffix3370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_0.l ([0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2363175950160453542, 1507580962161041078, 2030318897512587022, 1, 1, 1, 1, 1, 1165174959736389630, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3370
  | decide +kernel

theorem ok_root_8_0_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_0.r suffix3370 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.l T4_0.r T5_0.r ([2777111291743129182] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_8_0_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_0.l suffix3371 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_8_0_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_0.r suffix3371 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.r T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_8_0_0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_0.l suffix3371 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_8_0_0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_0.r suffix3371 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_8.r T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_8_0_0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_0.l suffix3371 = some suffix3459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_0.l ([0, 3581604538452593814, 0, 9, 3155363428421725246, 9, 2982968878590282666, 4505326105444253242, 3408122597388553582, 1, 2326490145371844430, 2741410065206742614, 4006684469712501738, 5, 3536463066372451130, 4195316349566181062, 4475915019804343646, 2820777985641393374, 2749784547167838206, 3228031749628518118, 4078951898672668526, 3055835722017259518, 3571791749664280574, 0, 2865316598933159190, 3190599803975904430, 619, 3354012782664339454, 1, 1, 1, 1, 1, 1, 3094910987948359678, 2885136761486913534, 1, 1, 1, 1, 3571502122538384638, 3861336815003380830, 619, 4520659817681313790, 1, 3028391387560471966, 2343958912057888766, 2966501553488076798, 3044439911742913742, 4031694412172205782, 2874269881075388414, 3682167690145959854, 1, 1, 1, 1, 3484080113011740670, 1, 2551071315013423102, 3029190991015849982, 4059539927732330062, 3343810883410206678, 3796540826329460486, 0, 3850584425514355330, 4608199778525216022, 4610217497839729530, 3224584703410097950, 3600005337989688806, 2866033335820976126, 3628565557084815358, 17, 3895619036629962334, 4168213403221826654, 1, 1, 2424108552052428798, 3146046782623662078, 4608111878714530050, 3527569780397580070, 3943500821013994822, 4174842381764651530, 3062814702863802366, 4005925916415893454, 3826124926705229822, 3270174210036420606, 2866050541854187518, 3245178995578814462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3459
  | decide +kernel

theorem ok_root_8_0_0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_0.r suffix3459 = some suffix3460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.l T4_0.l T5_0.r ([3465696717017145342] ++ tail) = some tail from by
      intro tail
      rfl) suffix3460
  | decide +kernel

theorem ok_root_8_0_0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_0.l suffix3460 = some suffix3598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_0.l ([0, 0, 2868122167210417270, 5, 5, 5, 5, 5, 619, 3021595565206019342, 2300501094591110018, 5, 2039266467739869070, 2526112125902921438, 5, 5, 5, 5, 5, 5, 5, 5, 619, 3219472508822493938, 5, 5, 5, 5, 5, 5, 3128978423918107870, 2345084289944656674, 5, 2471018270665219454, 2858674888795758006, 5, 0, 619, 2787320007451745854, 2084248950348454966, 2426821253990980586, 1714703615064776702, 2246800670604664830, 1768979684583808358, 2120532824988589326, 619, 2489976338224521182, 1831959195839110414, 2228618628205386918, 1, 1, 1507700374511820342, 1913323047167729086, 619, 3057245783330921442, 2336309800834439898, 2624838934726711970, 2065861155309493886, 2534758377033047494, 5, 5, 627, 2867970973078920478, 2129051661711186842, 2471672322377915210, 1696319437965123582, 2282442101150981894, 1804792806011575526, 2147360720214301822, 2939800031428878030, 2155888807554063398, 2462357504454040662, 2155633934874976006, 2624456320979312446, 2002731476176608422, 2309151871865986238, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 627, 3291213105031289346, 5, 5, 2389909171135847598, 5, 5, 5, 4607297712243997994, 3173969526307953394, 2390119711409969754, 2678714785918360074, 2110421888512564718, 2588458207886187798, 2047855244687186898, 5, 5, 5, 5, 5, 5, 5, 5, 3118875795506862482, 3452986038367033634, 5, 5, 2443477137873706062, 2840461892449737618, 5, 5, 3029568876913368382, 2362913738866039682, 5, 2425630036213112270, 2759291777281170934, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3598
  | decide +kernel

theorem ok_root_8_0_0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_0.r suffix3598 = some suffix3599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.l T4_0.r T5_0.r ([4273912684074281174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3599
  | decide +kernel

theorem ok_root_8_0_0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_0.l suffix3599 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_0.l ([2537614124734820350] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

theorem ok_root_8_0_0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_0.r suffix3600 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.r T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

theorem ok_root_8_0_0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_0.l suffix3600 = some suffix3606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_0.l ([0, 1, 2236549426531278422, 2570132097243029094, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3606
  | decide +kernel

theorem ok_root_8_0_0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_0.r suffix3606 = some suffix3607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_0.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_8.r T4_0.r T5_0.r ([3020140139083996646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3607
  | decide +kernel

theorem ok_root_8_0_0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_0.l suffix3607 = some suffix3628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_0.l ([0, 2981881085055053822, 2550595163061284862, 2965849059226087334, 1, 1, 1, 1, 13, 1, 1, 17, 2901471357077491710, 3208823537155649438, 1, 2487501419214589950, 2866612233584005118, 2523085082157830142, 13, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3628
  | decide +kernel

theorem ok_root_8_0_0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_0.r suffix3628 = some suffix3629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_8.l T4_0.l T5_0.r ([3127785157760937982] ++ tail) = some tail from by
      intro tail
      rfl) suffix3629
  | decide +kernel

theorem ok_root_8_0_0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_0.l suffix3629 = some suffix3694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_8.l.v).add T4_0.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_8.l T4_0.r T5_0.l ([0, 0, 1, 2156261202257698814, 1534624627500785182, 2003403162110664086, 1, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1884968168246591486, 2588474679639604814, 1885733900626435214, 2291466472855182358, 1, 1, 1534471103731211726, 1949149341260193094, 1560207592155488254, 13, 1570332118620315078, 13, 1, 1, 1, 1, 2624287971884916630, 1921666039112801662, 2291255332057390526, 1, 2327033448243765246, 1732488801286102470, 2102021039864159718, 1848807231711035390, 13, 1588372681785352070, 13, 1, 1, 1354168398367432574, 1, 2461376366893866854, 2885391197482860406, 2182716616658132150, 2471236795606506726, 2146221652122279870, 2570095904182771686, 2020569703977590054, 2309019621534997822, 2172846528552116222, 13, 1948458565089894014, 13, 1893747063578476542, 2317630047349465086, 1759307762757541542, 2110887072440000198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3694
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_10
