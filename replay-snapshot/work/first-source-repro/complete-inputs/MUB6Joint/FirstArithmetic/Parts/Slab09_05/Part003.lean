import MUB6Joint.FirstArithmetic.Parts.Slab09_05.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_9_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_9.r T5_8.l suffix2426 = some suffix2427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.l T4_9.r T5_8.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2427
  | decide +kernel

theorem ok_root_0_9_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.l T4_9.r T5_8.r suffix2427 = some suffix2428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.l.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.l T4_9.r T5_8.r ([7889489949036046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2428
  | decide +kernel

theorem ok_root_0_9_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_9.l T5_8.l suffix2428 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_9.l T5_8.l ([0, 8169254107980922, 1151908650733559814, 8382278857363630, 413120159486128134, 7629495913149414] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_0_9_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_9.l T5_8.r suffix2434 = some suffix2613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_9.l T5_8.r ([0, 504400874680022242, 2273167224450443922, 8768107148802290, 9, 8590743492777874, 2137680514003606590, 8090181449636498, 2011281370238696574, 0, 17, 17, 17, 711117746987851782, 1143911480936837462, 8969853057871998, 828659892456527082, 17, 17, 1, 2534627895208222726, 9, 1561590497542905862, 2444493977743192070, 1125001204593475590, 2264170101189424186, 1, 2759745281376383006, 9, 0, 17, 17, 17, 17, 2606433407897794610, 9, 9, 9, 17, 17, 17, 17, 9, 9, 9, 9, 3008292950659846882, 9, 9, 9, 9, 9, 9, 9, 1777447399135909658, 9, 2768423270607581822, 9, 9, 0, 296926966785077254, 1035516762776400710, 8644079822131790, 756197223015904970, 5, 1796167595339019158, 5, 1651973503777240530, 5, 1116027157420701122, 5, 854730756612683954, 5, 5, 5, 5, 1336392692211396614, 2391, 710678594618445830, 2415, 1714747441895862278, 2642277539451499102, 1345685540271050758, 2516089088839251170, 998587218143956998, 2407, 44145506355507238, 2415, 5, 2560878245616546914, 5, 2434689760762001050, 0, 2579121195466717586, 3118832231899900842, 2425691460275927850, 9, 2822359310997059610, 9, 9, 9, 2560798637348936450, 3127654549992561742, 2407465715015941142, 2965490079682645174, 2786075229804296514, 3199852709720423210, 2632768601168927378, 9, 2391, 2391, 2391, 9, 3362114684377839594, 9, 9, 9, 2407, 3465002799206280178, 2415, 3280390579244641382, 3352896155552413954, 3474203306349337322, 3100642126278695474, 9, 0, 21, 728806609555053106, 9, 21, 629410380564659106, 21, 5, 8258287648182798, 2029261348880365930, 9, 989963016550216118, 9, 9, 7804799357236354, 1920893165019470546, 1866744570993253398, 5, 2281435732280916178, 9, 0, 9, 9, 9, 9, 9, 9, 2308263712918658238, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2830197914073828414, 9, 9, 9, 9, 9, 9, 9, 2551695836803233010, 3118709455965141330, 2317289174375053178, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2613
  | decide +kernel

theorem ok_root_0_9_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_9.r T5_8.l suffix2613 = some suffix2614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_0.r T4_9.r T5_8.l ([7656214316979906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2614
  | decide +kernel

theorem ok_root_0_9_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_9.r T5_8.r suffix2614 = some suffix2619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_0.r.v).add T4_9.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_0.r T4_9.r T5_8.r ([0, 9, 1407536262662060666, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2619
  | decide +kernel

theorem ok_root_0_9_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_5.v).add T3_0.v).add T4_9.v).add T5_8.v) T1_9 T2_5 T3_0 T4_9 T5_8 suffix1934 = some suffix2619 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_5 T3_0 T4_9 T5_8 suffix1935 = some suffix2619
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1950)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1939)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1939)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1939)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1936)
            · exact ok_root_0_9_8_b0
            · exact ok_root_0_9_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1939)
            · exact ok_root_0_9_8_b2
            · exact ok_root_0_9_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1939)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1939)
            · exact ok_root_0_9_8_b4
            · exact ok_root_0_9_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1939)
            · exact ok_root_0_9_8_b6
            · exact ok_root_0_9_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1949)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1948)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1940)
            · exact ok_root_0_9_8_b8
            · exact ok_root_0_9_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1948)
            · exact ok_root_0_9_8_b10
            · exact ok_root_0_9_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1950)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1949)
            · exact ok_root_0_9_8_b12
            · exact ok_root_0_9_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1950)
            · exact ok_root_0_9_8_b14
            · exact ok_root_0_9_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1968)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1963)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1962)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1951)
            · exact ok_root_0_9_8_b16
            · exact ok_root_0_9_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1962)
            · exact ok_root_0_9_8_b18
            · exact ok_root_0_9_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1967)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1964)
            · exact ok_root_0_9_8_b20
            · exact ok_root_0_9_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1967)
            · exact ok_root_0_9_8_b22
            · exact ok_root_0_9_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2428)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2426)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1978)
            · exact ok_root_0_9_8_b24
            · exact ok_root_0_9_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2427)
            · exact ok_root_0_9_8_b26
            · exact ok_root_0_9_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2613)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2434)
            · exact ok_root_0_9_8_b28
            · exact ok_root_0_9_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2614)
            · exact ok_root_0_9_8_b30
            · exact ok_root_0_9_8_b31

theorem ok_root_0_9_9 : run_root_0_9 T5_9 suffix2619 = some suffix2786 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_9 ([0, 1607650540983083006, 1417812591645069310, 2804327312673320958, 1124921247463452670, 2408247626696347534, 3021095647014034934, 5, 2353969337541569886, 0, 9, 0, 2092733467539808254, 5, 1930419471702323198, 2687111353484422934, 3236163213642575854, 9, 2137171003079692286, 1, 1, 1791334064638668798, 3253808013036834814, 2443354289941532366, 1, 3181743160796086270, 5, 2758466462670651358, 0, 3316710162728013494, 5, 5, 9, 9, 9, 3316507646430383870, 5, 3109368572109524750, 5, 3298704010556640590, 3442652047095197126, 9, 9, 5, 5, 5, 9, 5, 9, 3644874938639724118, 5, 3424295356871503502, 5, 3573072104882441446, 9, 9, 9, 3510381989135617614, 9, 9, 3154087883616636926, 3518861543311060990, 2821024035752161278, 0, 3316313951995547470, 3482832737459359566, 3127215690232991558, 1, 3307543946605194662, 3451518397192605174, 3145432132594437590, 9, 3316129070833569678, 1, 3145071630219259766, 3325399886591430142, 3464897168780193310, 3163305681946570262, 3325338520098524710, 3626693251154308766, 3689725942082334406, 3433152885106126534, 3518694786667908822, 3563915234607549758, 3626904013789859230, 3397343732715072894, 9, 3626543562954338022, 3689602685111070430, 3442010421930667766, 1, 3563774376860274062, 3626789570091437518, 3406227674998500798, 3491752053093649886, 3501049214180363870, 2965288439557377398, 3235451443072847342, 3627765412622659582, 2488505253899357638, 3127971965253897974, 0, 2966061731239439470, 9, 2956781621173079326, 3289871960068648422, 9, 0, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 3325716460041063542, 9, 9, 9, 9, 9, 3343598805486185686, 3460560531711749422, 9, 9, 9, 13, 9, 9, 3537095732234800182, 9, 9, 9, 9, 9, 9, 9, 3536963687760374926, 3590945327817420022, 9, 9, 9, 9, 9, 9, 3433653437775457518, 9, 9, 9, 9, 9, 3528624476178771438, 0, 9, 9, 3199853482813320446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2786
  | decide +kernel

theorem ok_root_0_9_10 : run_root_0_9 T5_10 suffix2786 = some suffix2787 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_10 ([3565250991723585534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2787
  | decide +kernel

theorem ok_root_0_9_11 : run_root_0_9 T5_11 suffix2787 = some suffix2787 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2787
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix1933 = some suffix2787 := by
  have h12 : allH [] run_root_0_9 suffix2787 = some suffix2787 := rfl
  have h11 := prepend (f := run_root_0_9) ok_root_0_9_11 h12
  have h10 := prepend (f := run_root_0_9) ok_root_0_9_10 h11
  have h9 := prepend (f := run_root_0_9) ok_root_0_9_9 h10
  have h8 := prepend (f := run_root_0_9) ok_root_0_9_8 h9
  have h7 := prepend (f := run_root_0_9) ok_root_0_9_7 h8
  have h6 := prepend (f := run_root_0_9) ok_root_0_9_6 h7
  have h5 := prepend (f := run_root_0_9) ok_root_0_9_5 h6
  have h4 := prepend (f := run_root_0_9) ok_root_0_9_4 h5
  have h3 := prepend (f := run_root_0_9) ok_root_0_9_3 h4
  have h2 := prepend (f := run_root_0_9) ok_root_0_9_2 h3
  have h1 := prepend (f := run_root_0_9) ok_root_0_9_1 h2
  have h0 := prepend (f := run_root_0_9) ok_root_0_9_0 h1
  exact h0

theorem ok_root_0_10 : run_root_0 T4_10 suffix2787 = some suffix2791 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 0, 2687208299644948478, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2791
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix2791 = some suffix2792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2792
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2792 := by
  have h12 : allH [] run_root_0 suffix2792 = some suffix2792 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix2792 = some suffix2803 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 0, 0, 2884645781421578210, 0, 3172779065542019746, 4006550024352943862, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2803
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix2803 = some suffix2849 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3461580958724004082, 0, 3976685310689183818, 21, 21, 0, 4609258586027429022, 0, 4607935341224061810, 4607622535891764986, 4120799982496934762, 21, 0, 21, 21, 21, 21, 21, 4608380388449250218, 4607312359007587178, 4607452067007622150, 3814555620496411178, 4030728196116351722, 21, 4327966243696388586, 4608103517736323898, 4598182074680822514, 21, 4363994791372548834, 0, 3368699721453013226, 3481289600249997778, 3625405028709812442, 3769520139115555322, 17, 17, 3661433714009336114, 17, 3859592028575410658, 17, 3733491187653904922, 0, 0, 4490632030189267802, 0, 4165836716846582458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2849
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2849 = some suffix2873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([9, 21, 0, 4589176083607651022, 4609524507480189674, 0, 21, 4140050952376175106, 21, 4364892275573549562, 21, 0, 4156830016042829938, 4391017170124638786, 4165837017729108234, 4418038561915005466, 4138815325274253898, 0, 9, 9, 9, 0, 9, 4373108032614902610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2873
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2873 = some suffix2884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2472472558451116330, 0, 1841969834031506922, 9, 0, 0, 8247456403044410, 3898281926114125586, 2768867670872147482, 2894524240561047354, 3317246784532801842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2884
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2884 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([17, 0, 1616790248613577382, 17, 17, 0, 1760905642428547702, 1, 0, 936746275916944166, 117090508684776538, 1026537489867694086, 26949204307406854, 17, 8530073094289042, 17, 17, 0, 918732323773878774, 8864144484471422, 1134316197990404102, 368651459370610694, 665475841751592966, 522415839533733170, 8539143922669026, 198157079388779022, 8319611383682030, 8267040950498094, 0, 0, 21, 21, 0, 7522663818860410, 8196088711533374, 0, 0, 0, 8459189851772106, 396313514680373678, 8459155299063226, 378299158977884774, 0, 1481654417704796166, 0, 0, 2382253278624227334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2931 = some suffix2973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1940047158218940422, 0, 0, 0, 1, 567039039374180358, 8276039326290262, 8179394031022246, 0, 0, 7735058298352318, 0, 106357098596888582, 7461761090053794, 0, 0, 0, 21, 8371143290357106, 21, 8415080730183210, 21, 7857404803929266, 8257507020796454, 8336585824359158, 21, 21, 0, 504399755752686166, 540428655783445326, 8485501357311674, 765073067342893062, 657206570021527558, 7914588400960446, 8125617315464234, 0, 8626238258726762, 8556530797384686, 0, 17, 747595419318026286, 8477598432789698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2973
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2973 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2281947077218271238, 1, 2236788003955384326, 1, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2979 = some suffix2983 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1506782799264276870, 1534015159203233798, 1425885306952892422, 1124723699981336814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2983
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2983 = some suffix2987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([6925604605625522, 79334973737714006, 7066706294457222, 869924802827863882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2987
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2987 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2134713699504278394, 2170742732637391594, 3000247905674708450, 2127117501490742126, 0, 0, 9, 9, 3404728486420609666, 0, 2803000921548659338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_5.v).add T3_11.v).add v.v) T1_9 T2_5 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix2998 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix2998 = some suffix2999 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([2251806610700037350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2999
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix2999 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([17, 2215778397930490818] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix3001 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix3001 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix3001 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix3001 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([2569199473110557246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix3002 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([0, 9, 0, 9, 9, 9, 9, 1957501941526651630, 2020499473852343102, 9, 9, 9, 9, 2299230584935789446, 2308193906804577150, 2398643847884456310, 2434584683973116414, 9, 9, 2316980628208821182, 2325934990775845946, 0, 2543039450079888554, 13, 2875902065514533494, 2812024228102505866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

noncomputable def run_root_11_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_5.v).add T3_11.v).add T4_8.v).add v.v) T1_9 T2_5 T3_11 T4_8 v

theorem ok_root_11_8_0 : run_root_11_8 T5_0 suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_11_8_1 : run_root_11_8 T5_1 suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_11_8_2 : run_root_11_8 T5_2 suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_11_8_3 : run_root_11_8 T5_3 suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_11_8_4 : run_root_11_8 T5_4 suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_11_8_5 : run_root_11_8 T5_5 suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_11_8_6 : run_root_11_8 T5_6 suffix3028 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_11_8_7 : run_root_11_8 T5_7 suffix3028 = some suffix3033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_7 ([0, 1016887868726018798, 503226564857054418, 1678723852081930246, 1317604479312044630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3033
  | decide +kernel

theorem ok_root_11_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.l T4_8.l T5_8.l suffix3034 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.l T4_8.l T5_8.l ([1372131279566959970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_11_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.l T4_8.l T5_8.r suffix3035 = some suffix3036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.l T4_8.l T5_8.r ([1561194537345881474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3036
  | decide +kernel

theorem ok_root_11_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.l T4_8.r T5_8.l suffix3036 = some suffix3037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.l T4_8.r T5_8.l ([494426700852262618] ++ tail) = some tail from by
      intro tail
      rfl) suffix3037
  | decide +kernel

theorem ok_root_11_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.l T4_8.r T5_8.r suffix3037 = some suffix3038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.l T4_8.r T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3038
  | decide +kernel

theorem ok_root_11_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.r T4_8.l T5_8.l suffix3038 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.r T4_8.l T5_8.l ([571954820451451286] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_11_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.r T4_8.l T5_8.r suffix3039 = some suffix3058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.r T4_8.l T5_8.r ([0, 9, 9, 9, 908607482586449186, 1052766393429247482, 9, 5, 1669535783172891230, 1408503115624084278, 5, 9, 9, 1255072873627628762, 5, 1552310036717749078, 1723429015623296006, 1273254165976548378, 1462405144167470322] ++ tail) = some tail from by
      intro tail
      rfl) suffix3058
  | decide +kernel

theorem ok_root_11_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.r T4_8.r T5_8.l suffix3058 = some suffix3059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.l T3_11.r T4_8.r T5_8.l ([386577684048213386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3059
  | decide +kernel

theorem ok_root_11_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.r T4_8.r T5_8.r suffix3059 = some suffix3070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.l T3_11.r T4_8.r T5_8.r ([0, 485471625321408018, 611660126709675802, 1016923276435805258, 5, 917496613189506522, 5, 863642327502869786, 1070869294034138682, 233455313897363058, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3070
  | decide +kernel

theorem ok_root_11_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.l T4_8.l T5_8.l suffix3070 = some suffix3071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.l T4_8.l T5_8.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3071
  | decide +kernel

theorem ok_root_11_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.l T4_8.l T5_8.r suffix3071 = some suffix3072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.l T4_8.l T5_8.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3072
  | decide +kernel

theorem ok_root_11_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.l T4_8.r T5_8.l suffix3072 = some suffix3072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3072
  | decide +kernel

theorem ok_root_11_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.l T4_8.r T5_8.r suffix3072 = some suffix3073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.l T4_8.r T5_8.r ([701068581169272906] ++ tail) = some tail from by
      intro tail
      rfl) suffix3073
  | decide +kernel

theorem ok_root_11_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.r T4_8.l T5_8.l suffix3073 = some suffix3085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.r T4_8.l T5_8.l ([0, 9, 602331895830127994, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3085
  | decide +kernel

theorem ok_root_11_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.r T4_8.l T5_8.r suffix3085 = some suffix3106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.r T4_8.l T5_8.r ([0, 9, 9, 13, 764417304381793802, 908558571498989282, 9, 9, 9, 9, 9, 9, 1133492812018664730, 1327120950018344458, 9, 9, 9, 9, 13, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3106
  | decide +kernel

theorem ok_root_11_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.r T4_8.r T5_8.l suffix3106 = some suffix3107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.l T2_5.r T3_11.r T4_8.r T5_8.l ([35041465638889258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3107
  | decide +kernel

theorem ok_root_11_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.r T4_8.r T5_8.r suffix3107 = some suffix3121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.l T2_5.r T3_11.r T4_8.r T5_8.r ([0, 323262641970857698, 458423106702239722, 773222915050870434, 5, 710374564119488018, 908541494708434770, 62142357089056610, 179367656867281226, 9, 548068832335660826, 755190108311890026, 21, 7940273532033618] ++ tail) = some tail from by
      intro tail
      rfl) suffix3121
  | decide +kernel

theorem ok_root_11_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.l T4_8.l T5_8.l suffix3121 = some suffix3122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.l T4_8.l T5_8.l ([1984313068712555738] ++ tail) = some tail from by
      intro tail
      rfl) suffix3122
  | decide +kernel

theorem ok_root_11_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.l T4_8.l T5_8.r suffix3122 = some suffix3123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.l T4_8.l T5_8.r ([2164325172541420818] ++ tail) = some tail from by
      intro tail
      rfl) suffix3123
  | decide +kernel

theorem ok_root_11_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.l T4_8.r T5_8.l suffix3123 = some suffix3123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3123
  | decide +kernel

theorem ok_root_11_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.l T4_8.r T5_8.r suffix3123 = some suffix3123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3123
  | decide +kernel

theorem ok_root_11_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.r T4_8.l T5_8.l suffix3123 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.r T4_8.l T5_8.l ([0, 1813413914823631302, 5, 1606582669398716750, 9, 1453081989938574222, 1750336839704035726, 1291233861150507390, 1480279380714488390, 1903354120594653422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_11_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.r T4_8.l T5_8.r suffix3133 = some suffix3155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.r T4_8.l T5_8.r ([0, 5, 5, 2011668849292845358, 1795680999880487430, 5, 9, 9, 1642153949321204770, 5, 1894372742683484726, 2101476598272377574, 1669360084650529534, 1930515949040636902, 2227833333529260214, 9, 5, 5, 2263395490942189846, 2506475409941545430, 2119421272282509774, 2461571621350568646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3155
  | decide +kernel

theorem ok_root_11_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.r T4_8.r T5_8.l suffix3155 = some suffix3163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.l T3_11.r T4_8.r T5_8.l ([0, 1219480058738627142, 1115496933407429770, 872579630460134006, 1088668763790635830, 512467788288832610, 1570281537093251542, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3163
  | decide +kernel

theorem ok_root_11_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.r T4_8.r T5_8.r suffix3163 = some suffix3177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.l.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.l T3_11.r T4_8.r T5_8.r ([0, 5, 5, 5, 5, 1318317074514777098, 1633568962530825554, 719677360202388866, 5, 5, 1867431134389195478, 5, 1516326598511432930, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3177
  | decide +kernel

theorem ok_root_11_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.l T4_8.l T5_8.l suffix3177 = some suffix3178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.l T4_8.l T5_8.l ([1902597192738027074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3178
  | decide +kernel

theorem ok_root_11_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.l T4_8.l T5_8.r suffix3178 = some suffix3179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.l T4_8.l T5_8.r ([2046580448008410746] ++ tail) = some tail from by
      intro tail
      rfl) suffix3179
  | decide +kernel

theorem ok_root_11_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.l T4_8.r T5_8.l suffix3179 = some suffix3179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3179
  | decide +kernel

theorem ok_root_11_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.l T4_8.r T5_8.r suffix3179 = some suffix3179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.l.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3179
  | decide +kernel

theorem ok_root_11_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.r T4_8.l T5_8.l suffix3179 = some suffix3196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.r T4_8.l T5_8.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1803914117180146230, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3196
  | decide +kernel

theorem ok_root_11_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.r T4_8.l T5_8.r suffix3196 = some suffix3260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.l.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.r T4_8.l T5_8.r ([0, 9, 9, 9, 9, 9, 9, 1552011192893137954, 0, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 9, 9, 1579094569466823574, 1876164933206176946, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2271760738614359402, 9, 2452027370796057390, 2037960457235637014, 2407035595505136690, 9, 9, 17, 9, 9, 9, 2388414008879474146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3260
  | decide +kernel

theorem ok_root_11_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.r T4_8.r T5_8.l suffix3260 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.l.v) T1_9.r T2_5.r T3_11.r T4_8.r T5_8.l ([0, 980168904822044010, 692237578653705102, 935317489063142474, 350096111577183602, 781922242460493178, 21, 1452809534393336598, 926117420006593610, 1353263986452579450, 799523860252788146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_11_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.r T4_8.r T5_8.r suffix3271 = some suffix3453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_5.r.v).add T3_11.r.v).add T4_8.r.v).add T5_8.r.v) T1_9.r T2_5.r T3_11.r T4_8.r T5_8.r ([0, 1209738076478871074, 5, 0, 9, 9, 728160908455351554, 5, 845394892658402214, 917443630473602114, 665286237964371018, 719329407722796306, 9, 9, 9, 701033671675377234, 9, 9, 575161365779711186, 620179718327567778, 9, 5, 1025152433775187098, 5, 1133405589822759678, 1245942803948667814, 971302563314951102, 1070329038688195730, 9, 9, 9, 1042964504965068322, 9, 9, 881142506758202450, 971135360237942082, 0, 5, 5, 5, 1025512343444878626, 5, 800394166655391290, 5, 9, 5, 5, 5, 926345044683752906, 1079396882881255242, 683203656111920874, 809242752767572218, 5, 5, 1434997231274644634, 5, 5, 5, 5, 5, 5, 5, 1344775541937263978, 1668779576870164322, 1133115464781035218, 5, 557235246027183786, 1070495923550820634, 9, 1389380426573346914, 0, 9, 9, 21, 9, 9, 9, 9, 521021241429255754, 9, 9, 9, 21, 9, 9, 9, 9, 9, 9, 9, 9, 871932885694666242, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 566004340885493682, 664968994499361306, 9, 9, 9, 9, 9, 9, 9, 5, 9, 9, 1015828180034475994, 1452219921021803346, 9, 9, 9, 9, 1235580671309651438, 385728775172470770, 610759033980345114, 1731680910518457762, 5, 0, 9, 5, 5, 5, 1461887145342034502, 1659913664860123878, 1317772163424326422, 1515781185245508606, 9, 9, 9, 5, 9, 1578699209137189806, 1236592909253333950, 1425550725584909506, 1830848338129396102, 2127831011521425942, 1722727007513211486, 5, 5, 9, 2073576593796477678, 1650510976426832670, 1983399413204522018, 2272042368209368546, 1236716338022569410, 2038004995164477642, 0, 9, 9, 9, 9, 9, 9, 9, 1326269094794376618, 9, 9, 9, 9, 9, 17, 9, 9, 9, 1920067423185704242, 9, 17, 17, 17, 2235195242482096106, 1123466399843989362, 1911024553698532154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3453
  | decide +kernel

theorem ok_root_11_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_5.v).add T3_11.v).add T4_8.v).add T5_8.v) T1_9 T2_5 T3_11 T4_8 T5_8 suffix3033 = some suffix3453 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_5 T3_11 T4_8 T5_8 suffix3034 = some suffix3453
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3121)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3070)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3038)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3036)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3035)
            · exact ok_root_11_8_8_b0
            · exact ok_root_11_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3037)
            · exact ok_root_11_8_8_b2
            · exact ok_root_11_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3058)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3039)
            · exact ok_root_11_8_8_b4
            · exact ok_root_11_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3059)
            · exact ok_root_11_8_8_b6
            · exact ok_root_11_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3073)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3072)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3071)
            · exact ok_root_11_8_8_b8
            · exact ok_root_11_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3072)
            · exact ok_root_11_8_8_b10
            · exact ok_root_11_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3106)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3085)
            · exact ok_root_11_8_8_b12
            · exact ok_root_11_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3107)
            · exact ok_root_11_8_8_b14
            · exact ok_root_11_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3177)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3123)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3123)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3122)
            · exact ok_root_11_8_8_b16
            · exact ok_root_11_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3123)
            · exact ok_root_11_8_8_b18
            · exact ok_root_11_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3155)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
            · exact ok_root_11_8_8_b20
            · exact ok_root_11_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3163)
            · exact ok_root_11_8_8_b22
            · exact ok_root_11_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3179)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3179)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3178)
            · exact ok_root_11_8_8_b24
            · exact ok_root_11_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3179)
            · exact ok_root_11_8_8_b26
            · exact ok_root_11_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3260)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3196)
            · exact ok_root_11_8_8_b28
            · exact ok_root_11_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3271)
            · exact ok_root_11_8_8_b30
            · exact ok_root_11_8_8_b31

theorem ok_root_11_8_9 : run_root_11_8 T5_9 suffix3453 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_9 ([0, 5, 2264234478442428098, 1921970380365371842, 1948423149461633346, 1291509485944183974, 5, 0, 5, 5, 5, 2604534254952274018, 0, 5, 9, 2326365844714116898, 9, 3163209075236566634, 3315332676512954610, 0, 2164403752818186674, 5, 2055692195356286134, 1839748780480536302, 5, 5, 3450300408159804686, 3108528693572542294] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_11_8_10 : run_root_11_8 T5_10 suffix3481 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_11_8_11 : run_root_11_8 T5_11 suffix3481 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix3028 = some suffix3481 := by
  have h12 : allH [] run_root_11_8 suffix3481 = some suffix3481 := rfl
  have h11 := prepend (f := run_root_11_8) ok_root_11_8_11 h12
  have h10 := prepend (f := run_root_11_8) ok_root_11_8_10 h11
  have h9 := prepend (f := run_root_11_8) ok_root_11_8_9 h10
  have h8 := prepend (f := run_root_11_8) ok_root_11_8_8 h9
  have h7 := prepend (f := run_root_11_8) ok_root_11_8_7 h8
  have h6 := prepend (f := run_root_11_8) ok_root_11_8_6 h7
  have h5 := prepend (f := run_root_11_8) ok_root_11_8_5 h6
  have h4 := prepend (f := run_root_11_8) ok_root_11_8_4 h5
  have h3 := prepend (f := run_root_11_8) ok_root_11_8_3 h4
  have h2 := prepend (f := run_root_11_8) ok_root_11_8_2 h3
  have h1 := prepend (f := run_root_11_8) ok_root_11_8_1 h2
  have h0 := prepend (f := run_root_11_8) ok_root_11_8_0 h1
  exact h0

theorem ok_root_11_9 : run_root_11 T4_9 suffix3481 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([0, 0, 21, 8513118158477738, 8046452782635578, 8540052225513082, 1161003854376999082, 7796391414831114, 0, 7967924103256274, 728328222055340962, 21, 52533062726065686, 773013006501025898, 5, 114880668462226010, 1542002410019364350, 0, 1426785956169522302, 719913865063702326, 5, 2326490044073778806, 3083331751938891046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix3504 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([1480741643757915934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix3505 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2998 = some suffix3505 := by
  have h12 : allH [] run_root_11 suffix3505 = some suffix3505 := rfl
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

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_5.v) T1_9 T2_5 L3 L4 L5 suffix0 = some suffix3505 := by
  have h12 : allH [] run_root suffix3505 = some suffix3505 := rfl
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


end MUB6Joint.Seed0Native.Slab09_05
