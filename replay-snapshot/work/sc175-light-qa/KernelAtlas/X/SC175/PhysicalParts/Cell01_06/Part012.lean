import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_6_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_6.l T5_4.r suffix13317 = some suffix13475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_6.l T5_4.r ([0, 0, 119, 119, 119, 119, 1059, 1059, 4285452118904959878, 119, 119, 119, 119, 119, 1059, 4212532508341933514, 0, 119, 119, 119, 119, 119, 119, 119, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 119, 119, 119, 119, 119, 119, 119, 119, 119, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 3227211664279160066, 0, 1123, 1059, 2706503809431691518, 1059, 1059, 1123, 1059, 1059, 119, 119, 2976271688840389118, 1123, 119, 119, 2562142408060633614, 1123, 1059, 1123, 1059, 1059, 3291523783015284974, 3806078243368708170, 0, 1059, 1059, 1059, 1059, 1059, 1059, 119, 119, 119, 119, 1059, 1059, 1059, 1059, 3405618090291467442, 4094809997589296714, 4085530119736689638, 3681899400018927926, 4328047200452240514, 3888774711573529030, 2954369848661076794, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2757667517887957106, 0, 119, 119, 2876841014094439142, 1123, 119, 119, 2264579622025560862, 1123, 1059, 1123, 1059, 1059, 3336076500978639286, 119, 119, 1462468898672526506, 119, 119, 119, 1059, 119, 3091725538626577658, 17, 2990397970667313506, 2315668241343187122, 3125506325917894922, 3117638829512992234, 17, 3315291437659653810] ++ tail) = some tail from by
      intro tail
      rfl) suffix13475
  | decide +kernel

theorem ok_root_3_6_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_4.l suffix13475 = some suffix13475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13475
  | decide +kernel

theorem ok_root_3_6_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_4.r suffix13475 = some suffix13479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_4.r ([0, 2498520675252888278, 1876439527655720162, 2191418470500656642] ++ tail) = some tail from by
      intro tail
      rfl) suffix13479
  | decide +kernel

theorem ok_root_3_6_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_6.v).add T5_4.v) T1_1 T2_6 T3_3 T4_6 T5_4 suffix11859 = some suffix13479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_3 T4_6 T5_4 suffix11860 = some suffix13479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12388)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
            · exact ok_root_3_6_4_b0
            · exact ok_root_3_6_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_3_6_4_b2
            · exact ok_root_3_6_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12146)
            · exact ok_root_3_6_4_b4
            · exact ok_root_3_6_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12223)
            · exact ok_root_3_6_4_b6
            · exact ok_root_3_6_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12225)
            · exact ok_root_3_6_4_b8
            · exact ok_root_3_6_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
            · exact ok_root_3_6_4_b10
            · exact ok_root_3_6_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
            · exact ok_root_3_6_4_b12
            · exact ok_root_3_6_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12388)
            · exact ok_root_3_6_4_b14
            · exact ok_root_3_6_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12426)
            · exact ok_root_3_6_4_b16
            · exact ok_root_3_6_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12836)
            · exact ok_root_3_6_4_b18
            · exact ok_root_3_6_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12842)
            · exact ok_root_3_6_4_b20
            · exact ok_root_3_6_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13014)
            · exact ok_root_3_6_4_b22
            · exact ok_root_3_6_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13020)
            · exact ok_root_3_6_4_b24
            · exact ok_root_3_6_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13313)
            · exact ok_root_3_6_4_b26
            · exact ok_root_3_6_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13317)
            · exact ok_root_3_6_4_b28
            · exact ok_root_3_6_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13475)
            · exact ok_root_3_6_4_b30
            · exact ok_root_3_6_4_b31

theorem ok_root_3_6_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_5.l suffix13480 = some suffix13561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_5.l ([0, 1134728170356863822, 1490486014894928838, 1913825007289151494, 1472374886117666934, 2193162378386690054, 1769568343385174254, 305476595638859306, 377974629341328498, 737751636226602634, 792305683021165778, 0, 1026676963747558214, 855232057356317794, 1283523257646781022, 1143796907869467478, 954328811187467370, 1400616830677848710, 1089762560015594278, 171, 171, 1805941175089606902, 1373595190253424998, 171, 171, 1896013150356468014, 1481681564042342806, 171, 494530589534189090, 783438835265565614, 639015509467067578, 719939444995519850, 602625733658932786, 900549983290258366, 738121055096272066, 171, 171, 171, 909486796952302286, 171, 171, 1123, 1008583546480095974, 683655690790630278, 963750942195314742, 0, 1256404456266789734, 1062432751396844658, 1517710403708924582, 5, 1059, 5, 1625796777493639878, 5, 1059, 1355430811628728974, 1986085125623329110, 1589767937818677694, 1059, 1059, 2076157100898570630, 1688847103758725598, 1059, 701704873854367290, 1026677135240065990, 846225003878806730, 1059, 1059, 1059, 5, 171, 171, 1123, 1125703490602005238, 1059, 1059, 1059, 1059, 1052853956981552102, 1373516814973137134, 1071370393547174430] ++ tail) = some tail from by
      intro tail
      rfl) suffix13561
  | decide +kernel

theorem ok_root_3_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_5.r suffix13561 = some suffix13562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_5.r ([863632567801213334] ++ tail) = some tail from by
      intro tail
      rfl) suffix13562
  | decide +kernel

theorem ok_root_3_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_5.l suffix13562 = some suffix13563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_5.l ([926975314679033934] ++ tail) = some tail from by
      intro tail
      rfl) suffix13563
  | decide +kernel

theorem ok_root_3_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_5.r suffix13563 = some suffix13563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13563
  | decide +kernel

theorem ok_root_3_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_5.l suffix13563 = some suffix13603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_5.l ([0, 2499477323863027750, 1151977085393172202, 0, 1059, 1059, 5, 1059, 1059, 1059, 1059, 5, 1059, 1059, 1059, 5, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1408523819252970562, 1769754279561654694, 5, 0, 1059, 1059, 1059, 1059, 5, 2120788588017603262] ++ tail) = some tail from by
      intro tail
      rfl) suffix13603
  | decide +kernel

theorem ok_root_3_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_5.r suffix13603 = some suffix13604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_5.r ([1867596183740871302] ++ tail) = some tail from by
      intro tail
      rfl) suffix13604
  | decide +kernel

theorem ok_root_3_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_5.l suffix13604 = some suffix13605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_5.l ([2003000879451165542] ++ tail) = some tail from by
      intro tail
      rfl) suffix13605
  | decide +kernel

theorem ok_root_3_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_5.r suffix13605 = some suffix13605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13605
  | decide +kernel

theorem ok_root_3_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_5.l suffix13605 = some suffix13739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_5.l ([0, 2642740125266444294, 1, 2813912026507591686, 2408605120116125702, 1, 1, 0, 171, 171, 171, 1, 171, 171, 2427367924138299398, 1, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 1471724508296237062, 2138407850881318918, 1, 0, 171, 171, 2508485485256585222, 2049135443315257446, 1059, 1059, 2580560654200016942, 2139207418598895766, 171, 171, 1, 1, 1059, 2526261994595741702, 3003600278569689094, 1, 171, 171, 171, 171, 171, 171, 1059, 1059, 171, 171, 171, 171, 171, 171, 1059, 171, 0, 1445449984886436286, 1, 1544537921166504406, 5, 1751897430032199934, 171, 1, 2004002183644467206, 1, 1, 171, 899810438252852426, 1220217458820903454, 1059, 5, 1328321399013503542, 5, 171, 171, 171, 1, 171, 1255718074259075878, 1787873622379810822, 1, 2345626184180674566, 1859245645541969926, 0, 171, 171, 171, 171, 171, 171, 171, 1, 1, 0, 171, 171, 1, 1, 1, 1, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 1, 2380198928784171014, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix13739
  | decide +kernel

theorem ok_root_3_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_5.r suffix13739 = some suffix13742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_5.r ([0, 1372539102162841942, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix13742
  | decide +kernel

theorem ok_root_3_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_5.l suffix13742 = some suffix13743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_5.l ([2281700776569970694] ++ tail) = some tail from by
      intro tail
      rfl) suffix13743
  | decide +kernel

theorem ok_root_3_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_5.r suffix13743 = some suffix13743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13743
  | decide +kernel

theorem ok_root_3_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_5.l suffix13743 = some suffix13840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_5.l ([0, 3003098300505198598, 2606780958299852806, 3183224547238424582, 3272879224132239366, 1, 0, 1059, 1059, 1059, 2211264986783117502, 1059, 1059, 1059, 1059, 1059, 1059, 3066694662298877958, 2652468577477652486, 1059, 1059, 1059, 2715562926863888390, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 0, 5, 5, 1059, 2094109308932116486, 5, 1, 5, 5, 1059, 5, 1059, 1059, 1059, 1059, 1354770817610675014, 1059, 5, 1059, 1059, 1059, 5, 2588873297298182150, 2102466310351499270, 3928389918241321914, 2381033285586252014, 2832093979220529158, 2354676547916148742, 0, 3575153086045356038, 1, 1, 1, 1059, 3111431248307445766, 1, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 4448073797300318214, 1, 1, 1, 1059, 1059, 1, 3118300821972504582, 3065731688415436806, 1, 4608227355309421022, 2948065339376898054, 3236842051411296262, 2804513530105098246] ++ tail) = some tail from by
      intro tail
      rfl) suffix13840
  | decide +kernel

theorem ok_root_3_6_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_5.r suffix13840 = some suffix13845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_5.r ([0, 1678664979126940086, 5, 2299889628707581958, 2515921501517647878] ++ tail) = some tail from by
      intro tail
      rfl) suffix13845
  | decide +kernel

theorem ok_root_3_6_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_5.l suffix13845 = some suffix13846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_5.l ([2632963920380555270] ++ tail) = some tail from by
      intro tail
      rfl) suffix13846
  | decide +kernel

theorem ok_root_3_6_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_5.r suffix13846 = some suffix13847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_5.r ([2434743535400013830] ++ tail) = some tail from by
      intro tail
      rfl) suffix13847
  | decide +kernel

theorem ok_root_3_6_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_5.l suffix13847 = some suffix13975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_5.l ([0, 7390472636561666, 7905507364476754, 7363835031624074, 7398659096181026, 8072512436942722, 0, 171, 171, 368641373940741546, 21, 171, 223852679879718938, 485734929791972802, 377428379072198266, 171, 171, 171, 171, 171, 171, 171, 171, 171, 21, 21, 7073130807638562, 7143336452143602, 52865886796642282, 21, 171, 171, 171, 171, 171, 171, 171, 171, 7355108371035898, 8196293629219882, 7931784436004106, 0, 119, 1059, 602828477053269458, 485523523188553346, 119, 1059, 119, 1059, 171, 171, 1059, 701837248814904594, 119, 1059, 1059, 1059, 119, 1059, 119, 115775273726638170, 119, 1059, 119, 1059, 119, 171, 1059, 241876230754793330, 119, 1059, 119, 1059, 223404521743710010, 412579614947275794, 260124421203686706, 21, 6607697893292906, 7267799411423650, 0, 6483874514770898, 21, 171, 171, 21, 171, 171, 1123, 21, 5345004439576174, 21, 21, 7197886143330314, 0, 119, 6580386783730602, 119, 21, 119, 119, 119, 1059, 119, 171, 119, 7011734241745354, 119, 1059, 119, 1059, 119, 119, 119, 1059, 119, 21, 119, 5683357576191382, 6141256333147198, 21, 119, 1059, 119, 1059, 6422860150651442, 7074731991292034, 7144568637708362] ++ tail) = some tail from by
      intro tail
      rfl) suffix13975
  | decide +kernel

theorem ok_root_3_6_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_5.r suffix13975 = some suffix13976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_5.r ([6968810505869138] ++ tail) = some tail from by
      intro tail
      rfl) suffix13976
  | decide +kernel

theorem ok_root_3_6_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_5.l suffix13976 = some suffix13977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_5.l ([7268963171309146] ++ tail) = some tail from by
      intro tail
      rfl) suffix13977
  | decide +kernel

theorem ok_root_3_6_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_5.r suffix13977 = some suffix13977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13977
  | decide +kernel

theorem ok_root_3_6_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_5.l suffix13977 = some suffix14104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_5.l ([0, 394506070850009594, 440347570166822882, 5, 0, 119, 1059, 119, 1059, 119, 1059, 119, 119, 1059, 119, 1059, 119, 1059, 1059, 1059, 119, 119, 119, 1059, 119, 1059, 119, 1059, 119, 1059, 119, 1059, 119, 1059, 119, 1059, 655538807805835154, 0, 5, 5, 1059, 1059, 1059, 1751898228107260478, 5, 1059, 1059, 5, 119, 5, 5, 119, 119, 1059, 1211466204120445694, 5, 119, 1059, 1337566967791178534, 5, 665347094923441538, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 119, 119, 119, 1059, 119, 1059, 1059, 1059, 1059, 5, 0, 1059, 1059, 1059, 1059, 5, 6299602634087542, 7206106191092306, 140967486097980838, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 6035565845519106, 591474490446182390, 7030073240451250, 1720821409413855954, 338875087266511770, 492926731900942818, 313045977533511970] ++ tail) = some tail from by
      intro tail
      rfl) suffix14104
  | decide +kernel

theorem ok_root_3_6_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_5.r suffix14104 = some suffix14105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_5.r ([339777253476923210] ++ tail) = some tail from by
      intro tail
      rfl) suffix14105
  | decide +kernel

theorem ok_root_3_6_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_5.l suffix14105 = some suffix14106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_5.l ([448533893352519370] ++ tail) = some tail from by
      intro tail
      rfl) suffix14106
  | decide +kernel

theorem ok_root_3_6_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_5.r suffix14106 = some suffix14106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14106
  | decide +kernel

theorem ok_root_3_6_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.l suffix14107 = some suffix14140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14140
  | decide +kernel

theorem ok_root_3_6_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.r suffix14140 = some suffix14141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.r ([6938459372888222] ++ tail) = some tail from by
      intro tail
      rfl) suffix14141
  | decide +kernel

theorem ok_root_3_6_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.l suffix14141 = some suffix14142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.l ([1061951337060028422] ++ tail) = some tail from by
      intro tail
      rfl) suffix14142
  | decide +kernel

theorem ok_root_3_6_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.r suffix14142 = some suffix14143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.r ([413414518710857934] ++ tail) = some tail from by
      intro tail
      rfl) suffix14143
  | decide +kernel

theorem ok_root_3_6_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.l suffix14143 = some suffix14176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.l ([0, 171, 171, 171, 171, 171, 171, 1059, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 119, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14176
  | decide +kernel

theorem ok_root_3_6_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.r suffix14176 = some suffix14209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.r ([0, 171, 171, 171, 665570682884584754, 171, 611030160627463914, 1059, 5, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 367809607143257938, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14209
  | decide +kernel

theorem ok_root_3_6_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.l suffix14209 = some suffix14210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.l ([925678836689367170] ++ tail) = some tail from by
      intro tail
      rfl) suffix14210
  | decide +kernel

theorem ok_root_3_6_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.r suffix14210 = some suffix14211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.r ([809572827144384878] ++ tail) = some tail from by
      intro tail
      rfl) suffix14211
  | decide +kernel

theorem ok_root_3_6_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.l suffix14211 = some suffix14235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14235
  | decide +kernel

theorem ok_root_3_6_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.r suffix14235 = some suffix14236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.r ([1587662151864340486] ++ tail) = some tail from by
      intro tail
      rfl) suffix14236
  | decide +kernel

theorem ok_root_3_6_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.l suffix14236 = some suffix14237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.l ([2425930713269682182] ++ tail) = some tail from by
      intro tail
      rfl) suffix14237
  | decide +kernel

theorem ok_root_3_6_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.r suffix14237 = some suffix14238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.r ([1759520491329114118] ++ tail) = some tail from by
      intro tail
      rfl) suffix14238
  | decide +kernel

theorem ok_root_3_6_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.l suffix14238 = some suffix14271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14271
  | decide +kernel

theorem ok_root_3_6_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.r suffix14271 = some suffix14302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.r ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14302
  | decide +kernel

theorem ok_root_3_6_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.l suffix14302 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.l ([1961124121352298686] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_3_6_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.r suffix14303 = some suffix14304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.r ([1948566096616558598] ++ tail) = some tail from by
      intro tail
      rfl) suffix14304
  | decide +kernel

theorem ok_root_3_6_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.l suffix14304 = some suffix14329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14329
  | decide +kernel

theorem ok_root_3_6_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.r suffix14329 = some suffix14330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.r ([6194660292089946] ++ tail) = some tail from by
      intro tail
      rfl) suffix14330
  | decide +kernel

theorem ok_root_3_6_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.l suffix14330 = some suffix14331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.l ([7014100264858906] ++ tail) = some tail from by
      intro tail
      rfl) suffix14331
  | decide +kernel

theorem ok_root_3_6_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.r suffix14331 = some suffix14332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.r ([7118661654975962] ++ tail) = some tail from by
      intro tail
      rfl) suffix14332
  | decide +kernel

theorem ok_root_3_6_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.l suffix14332 = some suffix14365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.l ([0, 171, 171, 171, 171, 119, 171, 119, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 5493098698843942, 171, 119, 171, 119, 1059, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14365
  | decide +kernel

theorem ok_root_3_6_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.r suffix14365 = some suffix14366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.r ([5605958482384146] ++ tail) = some tail from by
      intro tail
      rfl) suffix14366
  | decide +kernel

theorem ok_root_3_6_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.l suffix14366 = some suffix14395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.l ([0, 1123, 1123, 1123, 1123, 1059, 1059, 1123, 1123, 171, 171, 1123, 1123, 1059, 171, 1123, 1123, 1123, 6950711178484010, 1123, 6809913560660378, 1123, 61864976809195178, 1123, 171, 1123, 1123, 1123, 1123] ++ tail) = some tail from by
      intro tail
      rfl) suffix14395
  | decide +kernel

theorem ok_root_3_6_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.r suffix14395 = some suffix14396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.r ([6925104550041098] ++ tail) = some tail from by
      intro tail
      rfl) suffix14396
  | decide +kernel

theorem ok_root_3_6_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.l suffix14396 = some suffix14397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.l ([1711376464917284354] ++ tail) = some tail from by
      intro tail
      rfl) suffix14397
  | decide +kernel

theorem ok_root_3_6_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.r suffix14397 = some suffix14398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.r ([5021233380414650] ++ tail) = some tail from by
      intro tail
      rfl) suffix14398
  | decide +kernel

theorem ok_root_3_6_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.l suffix14398 = some suffix14399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.l ([1533304147320054126] ++ tail) = some tail from by
      intro tail
      rfl) suffix14399
  | decide +kernel

theorem ok_root_3_6_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.r suffix14399 = some suffix14400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.r ([24966901201203206] ++ tail) = some tail from by
      intro tail
      rfl) suffix14400
  | decide +kernel

theorem ok_root_3_6_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.l suffix14400 = some suffix14429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14429
  | decide +kernel

theorem ok_root_3_6_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.r suffix14429 = some suffix14430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.r ([716079594724611626] ++ tail) = some tail from by
      intro tail
      rfl) suffix14430
  | decide +kernel

theorem ok_root_3_6_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.l suffix14430 = some suffix14443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.l ([0, 171, 171, 171, 171, 1123, 1123, 171, 171, 171, 171, 1123, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix14443
  | decide +kernel

theorem ok_root_3_6_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.r suffix14443 = some suffix14444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.r ([357723082909020326] ++ tail) = some tail from by
      intro tail
      rfl) suffix14444
  | decide +kernel

theorem ok_root_3_6_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.l T4_6.l T5_5.l suffix14106 = some suffix14444 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.r T3_3.l T4_6.l T5_5.l suffix14107 = some suffix14444
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14304)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14211)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14140)
            · exact ok_root_3_6_5_b24_b0
            · exact ok_root_3_6_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14142)
            · exact ok_root_3_6_5_b24_b2
            · exact ok_root_3_6_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14176)
            · exact ok_root_3_6_5_b24_b4
            · exact ok_root_3_6_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14210)
            · exact ok_root_3_6_5_b24_b6
            · exact ok_root_3_6_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14235)
            · exact ok_root_3_6_5_b24_b8
            · exact ok_root_3_6_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14237)
            · exact ok_root_3_6_5_b24_b10
            · exact ok_root_3_6_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14271)
            · exact ok_root_3_6_5_b24_b12
            · exact ok_root_3_6_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14303)
            · exact ok_root_3_6_5_b24_b14
            · exact ok_root_3_6_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14329)
            · exact ok_root_3_6_5_b24_b16
            · exact ok_root_3_6_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14331)
            · exact ok_root_3_6_5_b24_b18
            · exact ok_root_3_6_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14365)
            · exact ok_root_3_6_5_b24_b20
            · exact ok_root_3_6_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14395)
            · exact ok_root_3_6_5_b24_b22
            · exact ok_root_3_6_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14397)
            · exact ok_root_3_6_5_b24_b24
            · exact ok_root_3_6_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14399)
            · exact ok_root_3_6_5_b24_b26
            · exact ok_root_3_6_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14429)
            · exact ok_root_3_6_5_b24_b28
            · exact ok_root_3_6_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14443)
            · exact ok_root_3_6_5_b24_b30
            · exact ok_root_3_6_5_b24_b31

theorem ok_root_3_6_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_6.l T5_5.r suffix14444 = some suffix14451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_6.l T5_5.r ([0, 592638041672119490, 1200395679776633094, 1390268718436265990, 6299577866811514, 212774994420168186, 268080943741268750] ++ tail) = some tail from by
      intro tail
      rfl) suffix14451
  | decide +kernel

theorem ok_root_3_6_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_5.l suffix14451 = some suffix14452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_5.l ([664540152533258246] ++ tail) = some tail from by
      intro tail
      rfl) suffix14452
  | decide +kernel

theorem ok_root_3_6_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_5.r suffix14452 = some suffix14453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_5.r ([259373915094970374] ++ tail) = some tail from by
      intro tail
      rfl) suffix14453
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
