import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_07.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_11.l T5_10.l suffix12394 = some suffix12394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12394
  | decide +kernel

theorem ok_root_3_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_11.l T5_10.r suffix12394 = some suffix12394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_11.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12394
  | decide +kernel

theorem ok_root_3_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_11.r T5_10.l suffix12394 = some suffix12395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_3.r T4_11.r T5_10.l ([1841968843819741302] ++ tail) = some tail from by
      intro tail
      rfl) suffix12395
  | decide +kernel

theorem ok_root_3_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_11.r T5_10.r suffix12395 = some suffix12396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_3.r T4_11.r T5_10.r ([1877998562642317638] ++ tail) = some tail from by
      intro tail
      rfl) suffix12396
  | decide +kernel

theorem ok_root_3_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_3.v).add T4_11.v).add T5_10.v) T1_2 T2_7 T3_3 T4_11 T5_10 suffix12039 = some suffix12396 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_3 T4_11 T5_10 suffix12040 = some suffix12396
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12040)
            · exact ok_root_3_11_10_b0
            · exact ok_root_3_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12042)
            · exact ok_root_3_11_10_b2
            · exact ok_root_3_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
            · exact ok_root_3_11_10_b4
            · exact ok_root_3_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12047)
            · exact ok_root_3_11_10_b6
            · exact ok_root_3_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12048)
            · exact ok_root_3_11_10_b8
            · exact ok_root_3_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12050)
            · exact ok_root_3_11_10_b10
            · exact ok_root_3_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
            · exact ok_root_3_11_10_b12
            · exact ok_root_3_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
            · exact ok_root_3_11_10_b14
            · exact ok_root_3_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12066)
            · exact ok_root_3_11_10_b16
            · exact ok_root_3_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12068)
            · exact ok_root_3_11_10_b18
            · exact ok_root_3_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
            · exact ok_root_3_11_10_b20
            · exact ok_root_3_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
            · exact ok_root_3_11_10_b22
            · exact ok_root_3_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12083)
            · exact ok_root_3_11_10_b24
            · exact ok_root_3_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12107)
            · exact ok_root_3_11_10_b26
            · exact ok_root_3_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
            · exact ok_root_3_11_10_b28
            · exact ok_root_3_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12395)
            · exact ok_root_3_11_10_b30
            · exact ok_root_3_11_10_b31

theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix12396 = some suffix12580 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_11 ([0, 0, 693156035946215570, 710392882165537578, 0, 9, 9, 9, 8767402824743538, 9, 9, 8301759742270242, 8450924358933290, 9, 9, 9, 9, 0, 1660520230217815698, 2011958755545052386, 9, 2821736691146945238, 3465601329408241854, 3707455640096461978, 3135950966519228890, 0, 9, 710313923486931482, 1984155439129409194, 1506818005121898626, 0, 1052701517959174266, 9, 0, 451, 451, 451, 451, 9, 451, 451, 8829104358627578, 9, 451, 451, 9, 451, 451, 451, 451, 451, 451, 9, 451, 451, 451, 540025264839579442, 451, 451, 451, 882158150596163122, 9, 451, 451, 1749792362415110514, 1444852982934779354, 440357275970132546, 9, 0, 8591696039549458, 9, 747, 747, 9, 9, 747, 747, 8407055604902610, 8126052671961986, 747, 747, 8521456094018090, 9, 747, 747, 35701408849951034, 665277961573038554, 1611, 451, 422870256495417338, 9, 225177619321018194, 719589214600616066, 8416031717685914, 260050855211957058, 71, 8011900855000042, 8600792277277082, 9, 8785106923116890, 747, 1070030413917768482, 9, 665906358238402658, 9, 2146328860151223674, 2451747295988979650, 0, 451, 451, 451, 451, 2200995934475645622, 9, 451, 451, 1552649223348942058, 1876007552730846882, 451, 451, 1714787597470921786, 1912264902139622858, 451, 451, 3100968329758634174, 3397292128684986854, 451, 451, 2966088987774546102, 3136575652409373126, 451, 451, 2677726910485623374, 2892977008658789458, 451, 451, 2587892300789051934, 2731322136218891182, 2939207835650617494, 451, 3018646884155848450, 2669141743131161118, 9, 1470868295630837802, 1965499376800344410, 0, 926798606126339906, 1434742840372828282, 71, 451, 1165515723116549666, 1516027368487491434, 1228838333245814026, 1570149642953946802, 71, 997981766296877626, 71, 71, 701671504394975282, 1142299054059059442, 71, 1034326960671914194, 71, 2406649941812680362, 71, 71, 2092628506184774606, 2299029434448532906, 207, 2641153472547517490, 71, 71, 71, 71, 207, 1884751148367525778, 71, 71, 2289292614738741626, 1678262430879643362, 1777631610284012882, 2199950251235891106, 2604790256488852106, 2335910907029296754] ++ tail) = some tail from by
      intro tail
      rfl) suffix12580
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix12036 = some suffix12580 := by
  have h12 : allH [] run_root_3_11 suffix12580 = some suffix12580 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

theorem ok_root_3 : run_root T3_3 suffix9552 = some suffix12580 := by
  have h12 : allH [] run_root_3 suffix12580 = some suffix12580 := rfl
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

theorem ok_root_4 : run_root T3_4 suffix12580 = some suffix12633 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3546815990549686418, 3879264558252239258, 0, 0, 0, 0, 4241314685983326214, 4609603930151240486, 0, 3708057438027770394, 4012715082279168154, 3770031117793499066, 4070502004011852302, 0, 21, 21, 3592095698890762690, 21, 3834165413063915434, 9, 4167747211152312226, 4156828438338233594, 3206569260417959714, 4039734354499593706, 4607909422921351550, 0, 17, 0, 0, 0, 2386915123834742706, 2224785443003659954, 2134714270023521754, 1666339874895958958, 17, 2296843285764224346, 17, 2332872439634694694, 17, 1738397193702623658, 1279030066339313922, 17, 0, 1990598108076463522, 1261534556150821542, 2071663201761440646, 2395922186070430922, 2035784363685179462, 2476987185463161510, 0, 1298412806273495486, 2000468271911924510, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12633
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix12633 = some suffix12653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4015489307290125594, 4608724570795786998, 0, 0, 3198452524600775006, 4087450264563975290, 4608298149036483542, 0, 3458772243546842794, 3288594464431412818, 9, 3089475971165226066, 2801246015136212442, 0, 0, 0, 0, 2747230242580639750, 2506062676480554450, 2397739259063416242] ++ tail) = some tail from by
      intro tail
      rfl) suffix12653
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix12653 = some suffix12664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 4229749388477947910, 4608586526923801630, 4255909235388973422, 3341678494028408442, 2711174081896814306, 2837275172362531970, 2828918711488869006, 2991057412472696838, 2686320720651718662, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12664
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix12664 = some suffix12670 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2891317878474446138, 3152527009158492662, 3251702880708390918, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12670
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix12670 = some suffix12675 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([3179548040427156310, 3152526700214031246, 3071461460168967906, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12675
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix12675 = some suffix12687 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3734527355824161750, 3406183827031416838, 1, 3090818130330116102, 3949663697167757326, 1, 3279594871382163462, 3643418613612941470, 0, 1, 3914012866405449734, 3440756157984343578] ++ tail) = some tail from by
      intro tail
      rfl) suffix12687
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix12687 = some suffix12712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([9, 9, 4012978018160254982, 3135321852208275462, 3217156414466408454, 2884092403820732422, 3189655678573215750, 2866157410171904006, 2936355330557243774, 2919761586256863238, 1, 2551126139069056450, 2875121636903518214, 1, 3109280674539257862, 9, 0, 0, 1649509332865262366, 1902045163972976758, 2740127028465336326, 3280250610067816454, 9, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12712
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix12712 = some suffix12726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([9, 2946843912144109574, 2929111022245896198, 3027724591635980294, 2902511760829857798, 3245014759173656582, 2848749907083788294, 420316905336431810, 0, 2262860023704846342, 9, 9, 6372235898594422, 772099054994129302] ++ tail) = some tail from by
      intro tail
      rfl) suffix12726
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_7.v) T1_2 T2_7 L3 L4 L5 suffix0 = some suffix12726 := by
  have h12 : allH [] run_root suffix12726 = some suffix12726 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
