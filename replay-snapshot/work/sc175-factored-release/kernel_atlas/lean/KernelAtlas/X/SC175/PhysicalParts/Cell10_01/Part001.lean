import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_01.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_9_6_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix1400 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r ([0, 323, 19, 323, 19, 323, 19, 1063, 19, 323, 19, 323, 19, 323, 19, 19, 19, 323, 19, 323, 19, 323, 19, 19, 19, 323, 19, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_8_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.r T4_9.l T5_6.l suffix969 = some suffix1433 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_8.r T4_9.l T5_6.l suffix970 = some suffix1433
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
            · exact ok_root_8_9_6_b28_b0
            · exact ok_root_8_9_6_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix973)
            · exact ok_root_8_9_6_b28_b2
            · exact ok_root_8_9_6_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
            · exact ok_root_8_9_6_b28_b4
            · exact ok_root_8_9_6_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
            · exact ok_root_8_9_6_b28_b6
            · exact ok_root_8_9_6_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_8_9_6_b28_b8
            · exact ok_root_8_9_6_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_8_9_6_b28_b10
            · exact ok_root_8_9_6_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_8_9_6_b28_b12
            · exact ok_root_8_9_6_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_8_9_6_b28_b14
            · exact ok_root_8_9_6_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_8_9_6_b28_b16
            · exact ok_root_8_9_6_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
            · exact ok_root_8_9_6_b28_b18
            · exact ok_root_8_9_6_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
            · exact ok_root_8_9_6_b28_b20
            · exact ok_root_8_9_6_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
            · exact ok_root_8_9_6_b28_b22
            · exact ok_root_8_9_6_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_8_9_6_b28_b24
            · exact ok_root_8_9_6_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_8_9_6_b28_b26
            · exact ok_root_8_9_6_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_8_9_6_b28_b28
            · exact ok_root_8_9_6_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_8_9_6_b28_b30
            · exact ok_root_8_9_6_b28_b31

theorem ok_root_8_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.r T4_9.l T5_6.r suffix1433 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.r T4_9.l T5_6.r ([0, 9, 2307113817028193598, 9, 0, 9, 323, 323, 323, 323, 323, 323, 323, 323, 0, 9, 13, 9, 1087333433611668686, 9, 13, 13, 323, 9, 880361365230730430, 1811405794283581342, 9, 1478469301820501638, 1622228204701462526, 323, 1451518072758398702, 9, 323, 1604438020438503238, 447, 1280407675105414814, 323, 323, 323, 1253447649950306062, 1812139787015138470, 9, 0, 323, 323, 1424584435882340182, 323, 323, 19, 1235503620126183286, 19, 19, 19, 9, 9, 3000047596998970590, 9, 9, 2955451044598910374, 0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 9, 323, 323, 323, 323, 323, 323, 323, 323, 9, 0, 323, 9, 447, 2090267987844993022, 323, 9, 1901336989439365118, 2090408622287613950, 323, 323, 323, 447, 323, 323, 19, 323, 323, 2963842109320924798, 447, 2612386004935708590, 323, 9, 19, 2603501873673809870, 323, 323, 323, 447, 19, 323, 19, 19, 2424145173264534598, 0, 323, 19, 323, 323, 19, 323, 19, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 2415427948726627574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_8_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.r T4_9.r T5_6.l suffix1586 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.r T4_9.r T5_6.l ([0, 2064842969214621962, 1929242681813711762, 1893504061349567710, 1615221921744426482, 1362571981522172138, 1096824419587766778, 5, 1317773359492110994, 3667930629867050858, 3428620299829361094, 2244538207821633906, 2153837723507727330, 2605063294280538586, 2631258857082461638, 2145265561515334782, 0, 1210038684586349922, 447, 5, 1033897170408863930, 5, 1173623013560555594, 5, 447, 447, 926641641551303842, 447, 1071002914241123174, 447, 890327074198263530, 403, 403, 1317817229517002290, 403, 1570264824552625362, 403, 5, 403, 447, 403, 447, 403, 1318964588036755582, 403, 1165310242691486770, 403, 0, 447, 447, 447, 447, 1245152935852448450, 1388749153777704190, 1087597317823060722, 1190775488470580374, 447, 447, 447, 447, 447, 447, 447, 447, 403, 447, 403, 447, 403, 447, 403, 1478610040268659990, 403, 447, 403, 447, 403, 323, 403, 403, 1857905939483465394, 1605203411949803842, 0, 5, 1016629993595213330, 1063, 1063, 1063, 5, 1063, 1063, 1063, 1133468480012555954, 1063, 0, 1200213696601807682, 19, 5, 1163841851653209310, 1063, 19, 5, 863138547798907002, 19, 835984957108132154, 853586058984799026, 944211956745640186, 19, 5, 19, 1063, 19, 1308062593264466834, 1442678000272768390, 1063, 19, 1063, 19, 323, 19, 403, 19, 19, 19, 1063, 19, 5, 1668534852179204730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_8_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.r T4_9.r T5_6.r suffix1714 = some suffix1795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.r T4_9.r T5_6.r ([0, 1892782875419487614, 1281014606131751842, 1280609985077382566, 1182181704833121582, 1190766690780466942, 2558431612687019526, 2126341135991201198, 2558660310845087742, 2072579415397015286, 0, 447, 1703090696654172158, 13, 13, 1532398148332367590, 1703222552183631870, 1307482050211413526, 13, 447, 447, 447, 447, 447, 1334336521608916734, 447, 1122913630209179174, 447, 2180111273601904638, 447, 1792951583178674174, 2000169890913587198, 2171253513481129982, 1613265029737463534, 1784085044144730110, 447, 447, 447, 447, 19, 19, 447, 447, 1901301890841349670, 1523619648355810250, 1514177041771474366, 0, 19, 19, 1280548413385670230, 1397298955612585886, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1874596728986668894, 1433793946395696470, 1433336548766576406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1795
  | decide +kernel

theorem ok_root_8_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_6.v) T1_10 T2_1 T3_8 T4_9 T5_6 suffix443 = some suffix1795 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_1 T3_8 T4_9 T5_6 suffix444 = some suffix1795
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix483)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
            · exact ok_root_8_9_6_b0
            · exact ok_root_8_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
            · exact ok_root_8_9_6_b2
            · exact ok_root_8_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_8_9_6_b4
            · exact ok_root_8_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix449)
            · exact ok_root_8_9_6_b6
            · exact ok_root_8_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
            · exact ok_root_8_9_6_b8
            · exact ok_root_8_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix472)
            · exact ok_root_8_9_6_b10
            · exact ok_root_8_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix481)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix480)
            · exact ok_root_8_9_6_b12
            · exact ok_root_8_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix482)
            · exact ok_root_8_9_6_b14
            · exact ok_root_8_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_8_9_6_b16
            · exact ok_root_8_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
            · exact ok_root_8_9_6_b18
            · exact ok_root_8_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
            · exact ok_root_8_9_6_b20
            · exact ok_root_8_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
            · exact ok_root_8_9_6_b22
            · exact ok_root_8_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
            · exact ok_root_8_9_6_b24
            · exact ok_root_8_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_8_9_6_b26
            · exact ok_root_8_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
            · exact ok_root_8_9_6_b28
            · exact ok_root_8_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_8_9_6_b30
            · exact ok_root_8_9_6_b31

theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix1795 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_7 ([0, 2487635570267547890, 2497038134146615762, 2082083137313467338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix1799 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix1799 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix1799 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix1799 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix370 = some suffix1799 := by
  have h12 : allH [] run_root_8_9 suffix1799 = some suffix1799 := rfl
  have h11 := prepend (f := run_root_8_9) ok_root_8_9_11 h12
  have h10 := prepend (f := run_root_8_9) ok_root_8_9_10 h11
  have h9 := prepend (f := run_root_8_9) ok_root_8_9_9 h10
  have h8 := prepend (f := run_root_8_9) ok_root_8_9_8 h9
  have h7 := prepend (f := run_root_8_9) ok_root_8_9_7 h8
  have h6 := prepend (f := run_root_8_9) ok_root_8_9_6 h7
  have h5 := prepend (f := run_root_8_9) ok_root_8_9_5 h6
  have h4 := prepend (f := run_root_8_9) ok_root_8_9_4 h5
  have h3 := prepend (f := run_root_8_9) ok_root_8_9_3 h4
  have h2 := prepend (f := run_root_8_9) ok_root_8_9_2 h3
  have h1 := prepend (f := run_root_8_9) ok_root_8_9_1 h2
  have h0 := prepend (f := run_root_8_9) ok_root_8_9_0 h1
  exact h0

theorem ok_root_8_10 : run_root_8 T4_10 suffix1799 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 0, 2325110849796372146, 2370972656343193986, 1640510929114242382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1804 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix252 = some suffix1804 := by
  have h12 : allH [] run_root_8 suffix1804 = some suffix1804 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_1.v).add T3_9.v).add v.v) T1_10 T2_1 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1804 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1804 = some suffix1808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 2776358280232967114, 0, 2649624489914014942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1808
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1808 = some suffix1940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 0, 3280778927596903010, 3460975817838828050, 3082858106862967634, 3154669556274830234, 3398206957570497354, 3492615587111115586, 5, 2794768365598546546, 5, 3101022039129987602, 5, 3235223979182529458, 3433655067079613250, 3163790731689073210, 0, 3609462741498075538, 0, 3861383120213252570, 3987220267540683098, 3609401323507685658, 3725685484643424994, 3815427778430376650, 3545849277064419874, 3617651921944320490, 3126105069054098478, 0, 4014734171678185570, 4132012702656633050, 4284977000830998530, 4411675898332354482, 4492661681473853074, 13, 3879907743561160754, 13, 4195494191813367578, 4366604847030474194, 3825230937910679890, 3915162261747931402, 3942579743450208434, 4032555056342505538, 3879212637837335058, 3987052892983925170, 4077775804438681898, 4185704029088651402, 3735299597086497002, 3861585233195309146, 3951586934349895642, 3726266078112782706, 3807146290966436098, 3915725279925901474, 4023688680349636594, 0, 4112832831422470466, 4338606737494906802, 3923993788334217322, 4167654549651199746, 2776516644460042850, 0, 3663831607149598642, 3961324466390177450, 13, 5, 3573310739433134314, 3645227733488769138, 3771697958559422514, 3870689344092116850, 5, 3726688428125853450, 0, 3996675999256286818, 3501121118092139002, 3324579339382561934, 3071462958397357150, 0, 3698848553418889730, 3762162933803522426, 3834088646642768194, 3734631051209743090, 3806385300414929634, 3843130987076655658, 3923975989813582306, 5, 5, 3789193310648670426, 3617792478985329234, 3689603885598513706, 3744201243132696994, 3825081430224935242, 17, 3689656618997258986, 3752421235380722402, 5, 3662881320561809818, 3554412136509741826, 3608156342310673178, 3626799669633358434, 3680614252743236170, 0, 3914049633801738970, 4031767866507270530, 4184433080523561234, 3770356555170454018, 3914924870491707610, 4049694416049281090, 3842097532767312602, 3761375692638394922, 3859997651030252042, 5, 2965219047995611850, 0, 5, 5, 5, 3581781308688308634, 3645253924157397298, 3717162087760271570, 5, 3618249961713440866, 5, 3617774895531825610, 5, 0, 3644576745757088082, 3807049508492154954, 3690158159709607882, 3680574704877312410, 3761279013167831378, 3599742947962132762, 0, 3062455613265684650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1940
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1940 = some suffix2085 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([3227491453064190586, 0, 3907228458970782410, 3465945695935011178, 3483449775557188018, 3645632163933592274, 5, 3389120272157120970, 3673075798287325474, 0, 0, 9, 4448056582021961186, 4493092690040468594, 4330391022702958634, 4465420035698988842, 4014910076392314802, 4113954186935146234, 4159254099851745194, 4294309501101676194, 4474884562870081146, 4610010332872627466, 0, 4546379422013429234, 4492406569769637170, 4564947974274462598, 0, 4303914954597078370, 5, 3997141994131429186, 4132223783660426794, 4294687655658001946, 4483891865631855746, 5, 3970146879429154250, 3916350463980941990, 3618425926104127786, 0, 3861488536184166634, 3933449433395501194, 4005656543432284506, 4095570335229810898, 4222216542101706866, 4330215135487465362, 3816514026821654682, 3888492524783802418, 4032836565611845474, 3906638830043666658, 3996587806196504658, 4114130039711209474, 4231162212015675170, 3789131737695525426, 3851962324751489522, 3933616481534744946, 4005515866241243378, 5, 3726151711950117130, 3753463623456921802, 3825450917512091754, 3726186818870188474, 3789070182450731386, 3861602782272297226, 3942544541990525066, 0, 4221468986564417562, 4401314145157256994, 4501246583035139674, 3987483841613797282, 4113532026211014538, 4284449150361146986, 4393230440748553690, 4537249078064542762, 3950764577205000610, 4085441746656303410, 4122416097242650690, 4293254039426045762, 3798077433387686074, 3906427835840993242, 3878913605546023186, 3995686310437197954, 4050481554177136586, 4212400249412523698, 0, 4564877476647409034, 4060086766940461114, 4168111731408639842, 4609482464640332806, 3537528087073790050, 0, 5, 3843535616163715042, 5, 3987844464071677714, 3798613925956688002, 3888598086464837602, 3997045142702790570, 4114103703277934258, 5, 3789615574552680322, 3888985045678954330, 3997062803868358234, 5, 5, 5, 3798490815207053346, 3663241908609620314, 3726151660460841226, 3798596282239424690, 3870566035656546346, 5, 5, 3654225939207821482, 5, 3798587529305790418, 0, 4005577499441370882, 4167540200886506938, 4276198328863036754, 4501334630489674574, 3888615773391820426, 4159192613833938130, 3771178912273406050, 3888492524959963018, 3807031856168179866, 3914854536384092138, 3978538232198469466, 4140509703983601186, 3726134120015730730, 3824993590040336218, 3906586114118391530, 4059594384293762442, 0, 4258570777558783634, 4429751758587172130, 4294643649838322882, 3979021870824429538, 4087073232144832258, 5, 4006052325046097578, 4609878332635353374, 0, 4175021570472117038, 3663426695385333766, 3869739968650711078, 3280998706066595846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2085
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix2085 = some suffix2087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2087
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix2087 = some suffix2087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2087
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix2087 = some suffix2089 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 1206087805258505678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2089
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix2089 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([2210849606973406214, 1931276016528722834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix2091 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 0, 3425992238321469450] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix2094 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([0, 3547396320484398786, 0, 0, 1543551259301125278, 3406334198775848886, 4368238110930102302, 3976675839319226222, 0, 19, 323, 19, 19, 1063, 19, 323, 19, 19, 19, 19, 0, 1623850533881400934, 9, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 9, 2470376351561723638, 0, 2541766719563636270, 5, 0, 1063, 19, 19, 1063, 19, 19, 19, 19, 1063, 19, 19, 19, 5, 5, 0, 1042877979484725006, 2496247074627870718, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1875031757675859966, 1443152714518240854, 1397659415062749182, 1848810167043915774, 0, 2082803867185032430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix2177 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 2001835648566172862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix2179 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1804 = some suffix2179 := by
  have h12 : allH [] run_root_9 suffix2179 = some suffix2179 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add v.v) T1_10 T2_1 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix2179 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([6705979837549742, 6802328872480166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix2181 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 0, 302941409979330558, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_2.v).add v.v) T1_10 T2_1 T3_10 T4_2 v

theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix2185 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix2185 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

theorem ok_root_10_2_2 : run_root_10_2 T5_2 suffix2185 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix2185 = some suffix2237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_3 ([0, 2524500211204628206, 3173563275028102318, 0, 3574190355451083338, 9, 3592486357945031322, 3646477043094264338, 3628603072785791114, 2273454239933557442, 2696722184622762266, 3816522710368918582, 4087336976208993026, 2957020421352840902, 3083525822608698210, 3519443370646706986, 3799247114786052754, 3862174536048843314, 2624141309040214014, 3002742641731324818, 2065923301386865822, 1804434067484056678, 2642358370782157786, 0, 3272669332630411570, 3763962154026276858, 2462931025753737418, 3280902072806939218, 3547019079153883610, 3591984852712298866, 2083973391945047742, 2823078344353274850, 5, 2516965709276257026, 225178203635256974, 2856622525939457758, 0, 3653645151911288038, 3870407421922909178, 3654691215360040958, 3460263004103252962, 3672372128142859034, 3461186077119750022, 3563810576809335746, 0, 3298370895017417490, 3501358436350696034, 3037979714380635558, 5, 2776876584060066846, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2237
  | decide +kernel

theorem ok_root_10_2_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_2.l T5_4.l suffix2238 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_2.l T5_4.l ([0, 3591475365433949278, 3361396158055881546, 1723307034266356974, 1151051115075865758, 3073877956762802922, 2794356022075316698, 359495170772651510, 3536186880120855982, 3571406849091575350, 2000928962877296638, 1513885083497394174, 3171883399346396206, 3099250022219258974, 1244684968900407294, 374861526778974206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_10_2_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_2.l T5_4.r suffix2254 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_2.l T5_4.r ([0, 3098484667562400886, 923245218640899942, 2819261980735724590, 5302492118879622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_10_2_4_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix2260 = some suffix2261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l ([3574049824121280922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2261
  | decide +kernel

theorem ok_root_10_2_4_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix2261 = some suffix2262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r ([3555859761449564330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2262
  | decide +kernel

theorem ok_root_10_2_4_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix2262 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l ([3520296641964918826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_10_2_4_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix2263 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r ([3538258444305024810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_10_2_4_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix2264 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l ([2435122014455818794] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_10_2_4_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix2265 = some suffix2266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r ([2200820673602144626] ++ tail) = some tail from by
      intro tail
      rfl) suffix2266
  | decide +kernel

theorem ok_root_10_2_4_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix2266 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_10_2_4_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix2267 = some suffix2268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2268
  | decide +kernel

theorem ok_root_10_2_4_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix2268 = some suffix2269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l ([3637364591320758554] ++ tail) = some tail from by
      intro tail
      rfl) suffix2269
  | decide +kernel

theorem ok_root_10_2_4_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix2269 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r ([0, 203, 3907932352554964154, 13, 4007121744644518910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_10_2_4_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix2274 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l ([3628576856305563514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_10_2_4_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix2275 = some suffix2276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r ([3601537889693791754] ++ tail) = some tail from by
      intro tail
      rfl) suffix2276
  | decide +kernel

theorem ok_root_10_2_4_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix2276 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l ([1949160054189844994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_10_2_4_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix2277 = some suffix2278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r ([1471743584194906330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2278
  | decide +kernel

theorem ok_root_10_2_4_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix2278 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l ([2534610310482790466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_10_2_4_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix2279 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r ([2336478495546484498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_10_2_4_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix2280 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l ([3888228718434327574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_10_2_4_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix2281 = some suffix2312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r ([0, 4085920858680334618, 4257559261812365274, 4302533728443307914, 4094756636831259322, 1175, 4500868402482517978, 4041007990571014330, 13, 203, 4257576871304107834, 3986868140804938234, 4049799934403156354, 4311945719117256674, 4383897914699683650, 3887221258244332146, 3932186928765475402, 1175, 4040722109117241650, 1175, 3796542249605610534, 1175, 4049395073949899410, 3869373985477106186, 3914357239577582042, 1175, 4022830838730201306, 3751840470431439818, 3796744611267877778, 1175, 1644662683432906118] ++ tail) = some tail from by
      intro tail
      rfl) suffix2312
  | decide +kernel

theorem ok_root_10_2_4_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix2312 = some suffix2313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l ([4177206907725019754] ++ tail) = some tail from by
      intro tail
      rfl) suffix2313
  | decide +kernel

theorem ok_root_10_2_4_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix2313 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r ([0, 203, 4510244934783079946, 203, 203, 1175, 9, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 4185308093858453506, 203, 203, 1175, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_10_2_4_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix2346 = some suffix2347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l ([2722411260193009446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2347
  | decide +kernel

theorem ok_root_10_2_4_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix2347 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r ([2334451185082904454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_10_2_4_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix2348 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l ([2177492863676485354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_10_2_4_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix2349 = some suffix2374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r ([0, 1175, 9, 203, 203, 203, 203, 1175, 9, 203, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 203, 203, 203, 203, 1175, 1175, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2374
  | decide +kernel

theorem ok_root_10_2_4_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix2374 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l ([1303461956120264702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_10_2_4_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix2375 = some suffix2404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r ([0, 3996077530275649642, 203, 203, 956429977376886162, 1046414009266965386, 203, 203, 13, 203, 740573854980775082, 203, 203, 3851509111942289834, 3896501162127399282, 203, 203, 3698017185818483506, 3733931719569447666, 203, 203, 3833626646229817682, 3878627501089495322, 203, 203, 3644176309011094178, 3680099647453403746, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2404
  | decide +kernel

theorem ok_root_10_2_4_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix2404 = some suffix2437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l ([0, 203, 203, 203, 203, 1175, 203, 203, 203, 4177110177658443458, 203, 203, 203, 4267798084903245426, 203, 203, 203, 1175, 203, 203, 203, 1175, 203, 203, 203, 3978450168180643866, 203, 203, 203, 1175, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2437
  | decide +kernel

theorem ok_root_10_2_4_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix2437 = some suffix2470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2470
  | decide +kernel

theorem ok_root_10_2_4_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix2470 = some suffix2471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l ([2074289004576792574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2471
  | decide +kernel

theorem ok_root_10_2_4_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix2471 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r ([0, 2082470096987275262, 1667875572473384614, 537977841168158574, 722431912364207246, 243033172701346250, 6495807472066326, 1443399278747107190, 299678487589355042, 515604979488885678, 7128679844773750, 6878296388201846, 888721192529735678, 437979321258901502, 1175, 622772178502078318, 1175, 460958508215660542, 456630960072667134, 100561330738929466, 506377444103811070, 203, 484074250162630654, 6438234290540462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_10_2_4_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix2495 = some suffix2523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l ([0, 1175, 203, 1175, 203, 1175, 1175, 3021184037299824402, 203, 3084331120387024346, 203, 1247494631545091962, 203, 1175, 203, 1175, 203, 1175, 1175, 203, 1175, 203, 1175, 203, 1175, 1175, 1175, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2523
  | decide +kernel

theorem ok_root_10_2_4_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix2523 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.l.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r ([0, 203, 203, 203, 203, 1364429995194513202, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
