import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_01.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_10_9_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r suffix2900 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r ([1261091887313461246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_3_10_9_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l suffix2901 = some suffix2933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l ([0, 551, 595, 2527471718820634622, 2035633434400517830, 999, 999, 1801446656896184246, 2080669559481298510, 551, 595, 551, 595, 551, 595, 551, 595, 141063483331051518, 806747594959007742, 771251497369309182, 77802162762702846, 999, 752995395355774974, 1315153684134735870, 277332521149005182, 595, 9, 1113221368036233214, 999, 999, 177735050614276070, 2608360057719418878] ++ tail) = some tail from by
      intro tail
      rfl) suffix2933
  | decide +kernel

theorem ok_root_3_10_9_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r suffix2933 = some suffix2934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r ([2026625882560679686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2934
  | decide +kernel

theorem ok_root_3_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.r suffix2510 = some suffix2934 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.r suffix2511 = some suffix2934
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
            · exact ok_root_3_10_9_b11_b0
            · exact ok_root_3_10_9_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_3_10_9_b11_b2
            · exact ok_root_3_10_9_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
            · exact ok_root_3_10_9_b11_b4
            · exact ok_root_3_10_9_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_3_10_9_b11_b6
            · exact ok_root_3_10_9_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
            · exact ok_root_3_10_9_b11_b8
            · exact ok_root_3_10_9_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
            · exact ok_root_3_10_9_b11_b10
            · exact ok_root_3_10_9_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_3_10_9_b11_b12
            · exact ok_root_3_10_9_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2809)
            · exact ok_root_3_10_9_b11_b14
            · exact ok_root_3_10_9_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_3_10_9_b11_b16
            · exact ok_root_3_10_9_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
            · exact ok_root_3_10_9_b11_b18
            · exact ok_root_3_10_9_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_3_10_9_b11_b20
            · exact ok_root_3_10_9_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_3_10_9_b11_b22
            · exact ok_root_3_10_9_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_3_10_9_b11_b24
            · exact ok_root_3_10_9_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
            · exact ok_root_3_10_9_b11_b26
            · exact ok_root_3_10_9_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_3_10_9_b11_b28
            · exact ok_root_3_10_9_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_3_10_9_b11_b30
            · exact ok_root_3_10_9_b11_b31

theorem ok_root_3_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.r T4_10.l T5_9.l suffix2934 = some suffix3013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.r T4_10.l T5_9.l ([0, 7091757661223026, 6229311761308298, 6960374041245906, 0, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 5390135063124786, 422188054187341082, 403390220063471410, 0, 620719910674232698, 1116890654970876606, 999, 774018760548807722, 5, 1400617268378669630, 1301538171082691006, 5, 999, 5, 5, 0, 999, 327, 999, 327, 999, 999, 999, 999, 327, 327, 327, 327, 327, 327, 327, 327, 999, 999, 999, 999, 999, 999, 999, 5, 999, 999, 999, 999, 999, 999, 584089809392235570, 1023411049979704598, 7188634448509418, 6379008022846426, 188110987251939194, 133262374504233362, 60914913240938738] ++ tail) = some tail from by
      intro tail
      rfl) suffix3013
  | decide +kernel

theorem ok_root_3_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.r T4_10.l T5_9.r suffix3013 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.r T4_10.l T5_9.r ([0, 5036909507812654, 689056939810856382, 17, 734093288120900806, 447352411040774586, 779531960018828290, 0, 327, 999, 327, 999, 999, 999, 999, 999, 327, 327, 327, 327, 327, 327, 327, 327, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 327, 999, 999, 999, 999, 999, 1495200594874375230, 347948335044229394, 1234371576405685886, 1486193927985826626, 5257008818716254, 168164555397004334, 310823158108127022, 77741273229818754, 490897719057685910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_3_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.r T4_10.r T5_9.l suffix3062 = some suffix3227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.r T4_10.r T5_9.l ([0, 6732855560042978, 0, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 5301838881742662, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 1389092131199052346, 1702369074440343030, 418842545724136646, 1621304092421115038, 1327461403496756490, 0, 999, 999, 551, 999, 999, 999, 999, 999, 327, 327, 551, 327, 999, 327, 2027670961871381654, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 551, 551, 999, 999, 999, 999, 2191734966640445042, 0, 2189721383547398066, 999, 3636546744387122690, 3860183012515862882, 3199811929565947234, 999, 3833047065617930570, 551, 551, 3781691074633868094, 3960568423272388106, 3345074740931576406, 999, 3942404491294840306, 1680722266154158402, 999, 2786008305529226858, 3117027500837591898, 1804451872865314346, 999, 3071859563319671530, 551, 551, 9, 2860511015860050310, 2327612287183692718, 999, 2630585963418556454, 944466722897736606, 1279519270538986766, 2135656197735999594, 7153981918419618, 5922143266684270, 430396306212887402, 212363031113654270, 5684923733695678, 4731547546091406, 422474732957300642, 0, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 287171899853633802, 999, 999, 5, 999, 5, 999, 999, 999, 1453372772120049682, 0, 620720785433966594, 999, 9, 888123383469674494, 503504230242318242, 999, 752461739038068734, 1508299399471977826, 999, 9, 2387905184114375386, 1445213940575884522, 999, 1993523574550021954, 377446562726410458, 52118201273678894, 15966876609805718, 999, 15738418810060062, 9, 999, 9, 999, 800662365899970698, 240795641897286050, 591637736511642370] ++ tail) = some tail from by
      intro tail
      rfl) suffix3227
  | decide +kernel

theorem ok_root_3_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.r T4_10.r T5_9.r suffix3227 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.r T4_10.r T5_9.r ([0, 1432152075594894334, 17, 2197763922211949798, 17, 17, 17, 0, 999, 999, 999, 595, 999, 999, 999, 999, 327, 327, 327, 327, 327, 327, 327, 327, 999, 999, 999, 999, 999, 999, 999, 999, 999, 595, 595, 595, 999, 999, 999, 999, 0, 999, 17, 595, 999, 327, 595, 595, 595, 327, 17, 595, 999, 17, 999, 999, 999, 999, 595, 595, 595, 595, 999, 999, 999, 999, 0, 999, 595, 3422743695324437370, 17, 999, 999, 17, 595, 595, 595, 595, 999, 595, 4021978227676289378, 17, 999, 999, 2666139093278682266, 999, 999, 999, 999, 999, 595, 595, 595, 595, 999, 999, 999, 999, 0, 595, 595, 595, 595, 595, 595, 17, 595, 595, 595, 595, 595, 595, 1796944083205728086, 17, 0, 17, 999, 999, 999, 999, 999, 17, 999, 17, 364797877785173990, 17, 1324065250746044150, 17, 490899019446558366, 17, 0, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 595, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 1315056720995704374, 0, 999, 999, 999, 999, 999, 999, 999, 999, 999, 595, 999, 595, 999, 999, 999, 999, 999, 999, 716720505359413246, 1351085887330791358, 999, 999, 671455991106125822, 999, 999, 999, 150326751321390998, 999, 999, 999, 999, 999, 1990597472055291270, 1216418753974106510, 1360093232522816758, 1297043944587181430, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_3_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.l T4_10.l T5_9.l suffix3428 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.l T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_3_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.l T4_10.l T5_9.r suffix3428 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_3_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.l T4_10.r T5_9.l suffix3428 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.l T4_10.r T5_9.l ([6195405745299022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root_3_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.l T4_10.r T5_9.r suffix3429 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root_3_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.r T4_10.l T5_9.l suffix3429 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.r T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root_3_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.r T4_10.l T5_9.r suffix3429 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.r T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root_3_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.r T4_10.r T5_9.l suffix3429 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.r T4_10.r T5_9.l ([5650305860673038] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_3_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.r T4_10.r T5_9.r suffix3430 = some suffix3431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.r T4_10.r T5_9.r ([788137221238587006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3431
  | decide +kernel

theorem ok_root_3_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.l T4_10.l T5_9.l suffix3431 = some suffix3432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.l T4_10.l T5_9.l ([7451932980853830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3432
  | decide +kernel

theorem ok_root_3_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.l T4_10.l T5_9.r suffix3432 = some suffix3433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.l T4_10.l T5_9.r ([664113826177359374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3433
  | decide +kernel

theorem ok_root_3_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.l T4_10.r T5_9.l suffix3433 = some suffix3434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.l T4_10.r T5_9.l ([529571340210281966] ++ tail) = some tail from by
      intro tail
      rfl) suffix3434
  | decide +kernel

theorem ok_root_3_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.l T4_10.r T5_9.r suffix3434 = some suffix3439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.l T4_10.r T5_9.r ([0, 590927630236229630, 105720712261533358, 519683227271184382, 1234607297057062910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3439
  | decide +kernel

theorem ok_root_3_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.r T4_10.l T5_9.l suffix3439 = some suffix3440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.r T4_10.l T5_9.l ([6880925903592194] ++ tail) = some tail from by
      intro tail
      rfl) suffix3440
  | decide +kernel

theorem ok_root_3_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.r T4_10.l T5_9.r suffix3440 = some suffix3441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.r T4_10.l T5_9.r ([5582506707230126] ++ tail) = some tail from by
      intro tail
      rfl) suffix3441
  | decide +kernel

theorem ok_root_3_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.r T4_10.r T5_9.l suffix3441 = some suffix3442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.r T4_10.r T5_9.l ([6318824764612014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3442
  | decide +kernel

theorem ok_root_3_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.r T4_10.r T5_9.r suffix3442 = some suffix3451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.r T4_10.r T5_9.r ([0, 446408165537579006, 6219900817227254, 383268208921821182, 230837597205553150, 1085434789419458558, 5886177647181102, 59177925051678590, 1161934908607766174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3451
  | decide +kernel

theorem ok_root_3_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_3.v).add T4_10.v).add T5_9.v) T1_9 T2_1 T3_3 T4_10 T5_9 suffix1512 = some suffix3451 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_1 T3_3 T4_10 T5_9 suffix1513 = some suffix3451
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
            · exact ok_root_3_10_9_b0
            · exact ok_root_3_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
            · exact ok_root_3_10_9_b2
            · exact ok_root_3_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
            · exact ok_root_3_10_9_b4
            · exact ok_root_3_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_3_10_9_b6
            · exact ok_root_3_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
            · exact ok_root_3_10_9_b8
            · exact ok_root_3_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_3_10_9_b10
            · exact ok_root_3_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
            · exact ok_root_3_10_9_b12
            · exact ok_root_3_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
            · exact ok_root_3_10_9_b14
            · exact ok_root_3_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
            · exact ok_root_3_10_9_b16
            · exact ok_root_3_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_3_10_9_b18
            · exact ok_root_3_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_3_10_9_b20
            · exact ok_root_3_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3430)
            · exact ok_root_3_10_9_b22
            · exact ok_root_3_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_3_10_9_b24
            · exact ok_root_3_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
            · exact ok_root_3_10_9_b26
            · exact ok_root_3_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
            · exact ok_root_3_10_9_b28
            · exact ok_root_3_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_3_10_9_b30
            · exact ok_root_3_10_9_b31

theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix3451 = some suffix3466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_10 ([0, 2774749541997267930, 0, 2585071485645147590, 2431949660737293454, 2720180680798088254, 1891516902495891014, 2377906379058719402, 0, 17, 17, 17, 17, 17, 2179748338418502734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3466
  | decide +kernel

theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix3466 = some suffix3466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3466
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix1481 = some suffix3466 := by
  have h12 : allH [] run_root_3_10 suffix3466 = some suffix3466 := rfl
  have h11 := prepend (f := run_root_3_10) ok_root_3_10_11 h12
  have h10 := prepend (f := run_root_3_10) ok_root_3_10_10 h11
  have h9 := prepend (f := run_root_3_10) ok_root_3_10_9 h10
  have h8 := prepend (f := run_root_3_10) ok_root_3_10_8 h9
  have h7 := prepend (f := run_root_3_10) ok_root_3_10_7 h8
  have h6 := prepend (f := run_root_3_10) ok_root_3_10_6 h7
  have h5 := prepend (f := run_root_3_10) ok_root_3_10_5 h6
  have h4 := prepend (f := run_root_3_10) ok_root_3_10_4 h5
  have h3 := prepend (f := run_root_3_10) ok_root_3_10_3 h4
  have h2 := prepend (f := run_root_3_10) ok_root_3_10_2 h3
  have h1 := prepend (f := run_root_3_10) ok_root_3_10_1 h2
  have h0 := prepend (f := run_root_3_10) ok_root_3_10_0 h1
  exact h0

theorem ok_root_3_11 : run_root_3 T4_11 suffix3466 = some suffix3529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([5, 1435059570564144230, 0, 1506396277986872582, 9, 0, 1567824154845974526, 2206771361297313118, 1594282390852382366, 2161735176129326174, 0, 9, 2712116949911445262, 2326078124864449178, 2657616357898534446, 3001767336262863578, 9, 3082401490364713594, 1577934627683635198, 9, 1451231606552571902, 9, 2128130044334394162, 0, 2846282830723071702, 2729189111697067406, 3670970031157550902, 3490298263809539566, 3080469535075085486, 1990598433204662174, 2415269361806331902, 2342407273434632190, 2540037064252640854, 0, 2567157337514364294, 3036908286459144650, 1288486594237911038, 2019665726220438266, 1839055891793136330, 0, 17, 3161535173620747318, 17, 2927347769919662906, 1981591259837369942, 17, 2233793314772020982, 2440957992793656614, 2143721228163378486, 17, 771188019837104126, 707302030912561150, 1693360883342568798, 1866797819997260846, 0, 1307550317926076414, 1604929635281296518, 1963576800192880110, 2504009029956537726, 0, 3017418384227765242, 17, 2467979298232560570] ++ tail) = some tail from by
      intro tail
      rfl) suffix3529
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1453 = some suffix3529 := by
  have h12 : allH [] run_root_3 suffix3529 = some suffix3529 := rfl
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

theorem ok_root_4 : run_root T3_4 suffix3529 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 2524341478981901454, 0, 2522023188233063742, 17, 0, 0, 3554385647070145822, 21, 3443092444451826162, 4607750650299294986, 21, 4610067886405912002, 4096852471961101650, 3976684864902079850, 3881219701987258374, 3146759640770764806, 0, 0, 149765602066560762, 1333072510617844010, 977588412317956442, 0, 17, 247704811175107718, 17, 17, 5685820128222318, 1161935938544647342, 0, 17, 17, 1633147203566443514, 0, 0, 1963577765768207298, 2404929495794207466, 1279865941722258670, 1954569601374321766, 2368900801200368702, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix3571 = some suffix3581 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21, 21, 3519372309168999250, 4607567808164201382, 21, 21, 21, 0, 4176062039588380678, 3291213898227699718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3581
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3581 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([4114348725615478290, 3906761129760022534, 3754060825860972550, 1, 0, 0, 3137242543409504262, 0, 0, 2649825955402956806, 2027950528879718406, 2713967566742994950, 2740699854583447574, 0, 1516296911020288722, 0, 3119002222427324526, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_7.v).add v.v) T1_9 T2_1 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix3600 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix3600 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix3600 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix3600 = some suffix3600 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3600
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix3600 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix3601 = some suffix3626 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([0, 0, 1816942961791287414, 1052883431298536390, 0, 0, 1, 1, 1, 0, 1678237370550043134, 3209768411749801990, 3665040318247051270, 0, 2514665803478712326, 1, 3492904687037128710, 0, 1777544916368319522, 3484984932686864518, 9, 2381513993603705282, 3128962273044219090, 9, 3926591575981048406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3626
  | decide +kernel

noncomputable def run_root_7_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_7.v).add T4_6.v).add v.v) T1_9 T2_1 T3_7 T4_6 v

theorem ok_root_7_6_0 : run_root_7_6 T5_0 suffix3626 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_0 ([0, 2795789795293554722, 4152314609897964586, 0, 3575194004739492442, 13, 3755585787797331974, 2859271197905864170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_1 : run_root_7_6 T5_1 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_2 : run_root_7_6 T5_2 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_3 : run_root_7_6 T5_3 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_4 : run_root_7_6 T5_4 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_5 : run_root_7_6 T5_5 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_6 : run_root_7_6 T5_6 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_7 : run_root_7_6 T5_7 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_8 : run_root_7_6 T5_8 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_9 : run_root_7_6 T5_9 suffix3634 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_7_6_10 : run_root_7_6 T5_10 suffix3634 = some suffix3678 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_6 T5_10 ([0, 0, 1198643071746789382, 798372941094195206, 5651368475480526, 771206250493382766, 5453456177222214, 0, 5914563815372002, 21, 5712244977087810, 5896503301822202, 0, 6865158952711498, 6838152374458170, 7884860059224746, 7664575976540890, 6970651381814890, 6873284829624314, 422215720658430754, 7840437229427634, 0, 6828948393736282, 21, 21, 6837692678863082, 21, 7655453457759122, 21, 0, 167486122220319558, 0, 0, 7137699160586154, 6943593012443354, 854508224859933498, 332125809507638266, 764435974614633450, 0, 6846428340517274, 6775759242189314, 7804909310426190, 7611189583657986, 251069520250387630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3678
  | decide +kernel

theorem ok_root_7_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.l T4_6.l T5_11.l suffix3679 = some suffix3792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.l T4_6.l T5_11.l ([0, 2045715011605381126, 1, 1732556484575608838, 1, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 852609247139287046, 1, 1, 2144547878485254150, 2820478664572436486, 0, 1, 1, 1, 247, 247, 1, 1, 1, 1, 581606465689325750, 1550002921284014086, 1, 0, 247, 1, 1, 1, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1315340820759875590, 2045152109140115462, 1022395867714957318, 1837793063908585478, 302330512225980758, 247, 575, 247, 167424833347162662, 716643940039323654, 5321549074477822, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1, 1, 247, 247, 247, 247, 247, 247, 1, 247, 247, 247, 247, 798381428004327430, 2046282264612773894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3792
  | decide +kernel

theorem ok_root_7_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.l T4_6.l T5_11.r suffix3792 = some suffix3804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.l T4_6.l T5_11.r ([0, 3316736082227183622, 1, 0, 247, 247, 247, 1, 247, 247, 247, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3804
  | decide +kernel

theorem ok_root_7_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.l T4_6.r T5_11.l suffix3804 = some suffix3889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.l T4_6.r T5_11.l ([0, 1441863200314454022, 2415101732966875142, 5659426429899142, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 6010492333708642, 825822683743204238, 5879568904319486, 1113984305613475846, 6054318901686798, 1594660029166121022, 2585961278768816134, 0, 247, 247, 454871971734130910, 247, 247, 247, 247, 247, 247, 247, 5585036602152098, 247, 5, 575, 575, 575, 247, 575, 247, 5, 247, 5101329319940838, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 575, 2982207342225400222, 247, 247, 247, 247, 2000045508142395398, 247, 247, 247, 247, 5711279142385098, 1068717554077127738, 5677267212374614, 1181309507066122246, 276067771480011478] ++ tail) = some tail from by
      intro tail
      rfl) suffix3889
  | decide +kernel

theorem ok_root_7_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.l T4_6.r T5_11.r suffix3889 = some suffix3896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.l T4_6.r T5_11.r ([0, 3181653507348660318, 2596316526523646934, 3483227092758798534, 2821364437320713482, 2604938488233869318, 1974415956532097502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3896
  | decide +kernel

theorem ok_root_7_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.r T4_6.l T5_11.l suffix3896 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.r T4_6.l T5_11.l ([0, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 692735270883625602, 1742469391634328074, 8231863259548650, 0, 247, 247, 247, 247, 247, 247, 6829682975847602, 412576059799875590, 0, 159380805078488146, 967, 247, 247, 7401392980498850, 967, 247, 247, 247, 247, 69396773209715970, 967, 6319818424268194, 967, 7506885765913138, 967, 7392399344179754, 967, 141278445731140618, 7146186350991746, 7366182838630834, 0, 247, 1, 247, 247, 967, 247, 247, 247, 247, 967, 967, 247, 247, 967, 967, 247, 247, 1, 1, 332038711865690570, 2409424139453976626, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 6319612332914242, 247, 247, 247, 7304326929373730, 247, 247, 247, 6293224129279570, 247, 6301874235332290, 247, 7084510771624322, 247, 7031639858436490, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1097909330103479002, 0, 247, 247, 1498878594865098110, 967, 967, 967, 967, 967, 967, 1043813229167717462, 1615972331205610630, 503513172329401358, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1151969696910912814, 247, 247, 247, 520407646595265278, 1849285792542515206, 6891220806088090, 1400261534360633350, 7867035945114338, 0, 247, 247, 458191698169359414, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_7_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.r T4_6.l T5_11.r suffix4141 = some suffix4186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.r T4_6.l T5_11.r ([0, 0, 247, 247, 17, 4295517079573061638, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 4610784752315626514, 3021781046343641626, 0, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 0, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4186
  | decide +kernel

theorem ok_root_7_6_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.l suffix4187 = some suffix4216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.l ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4216
  | decide +kernel

theorem ok_root_7_6_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.r suffix4216 = some suffix4245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.r ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4245
  | decide +kernel

theorem ok_root_7_6_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.l suffix4245 = some suffix4246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.l ([7004209030592810] ++ tail) = some tail from by
      intro tail
      rfl) suffix4246
  | decide +kernel

theorem ok_root_7_6_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.r suffix4246 = some suffix4265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.r ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4265
  | decide +kernel

theorem ok_root_7_6_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.l suffix4265 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.l ([7923545332952058] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_7_6_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.r suffix4266 = some suffix4281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.r ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4281
  | decide +kernel

theorem ok_root_7_6_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.l suffix4281 = some suffix4282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4282
  | decide +kernel

theorem ok_root_7_6_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.r suffix4282 = some suffix4292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.r ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4292
  | decide +kernel

theorem ok_root_7_6_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.l suffix4292 = some suffix4293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.l ([6820255598065410] ++ tail) = some tail from by
      intro tail
      rfl) suffix4293
  | decide +kernel

theorem ok_root_7_6_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.r suffix4293 = some suffix4294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.r ([549436966415839670] ++ tail) = some tail from by
      intro tail
      rfl) suffix4294
  | decide +kernel

theorem ok_root_7_6_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.l suffix4294 = some suffix4295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4295
  | decide +kernel

theorem ok_root_7_6_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.r suffix4295 = some suffix4296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.r ([7083245329250266] ++ tail) = some tail from by
      intro tail
      rfl) suffix4296
  | decide +kernel

theorem ok_root_7_6_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.l suffix4296 = some suffix4297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4297
  | decide +kernel

theorem ok_root_7_6_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.r suffix4297 = some suffix4298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.r ([8029132892859154] ++ tail) = some tail from by
      intro tail
      rfl) suffix4298
  | decide +kernel

theorem ok_root_7_6_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.r T5_11.l.l suffix4298 = some suffix4298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4298
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
