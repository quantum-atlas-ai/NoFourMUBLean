import MUB6Joint.FirstArithmetic.Parts.Slab06_08.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_2_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_10.r T4_2.r T5_2.l suffix1814 = some suffix1851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.r T3_10.r T4_2.r T5_2.l ([0, 2396970524330062446, 2487969533610287110, 2352905997086889562, 1936274056449888422, 9, 1928454678271366490, 1893282637034447486, 2822070353948316914, 1875233942697678834, 0, 1479339190898013202, 1390286492875014526, 934228109262902394, 728213736553873822, 115408348221006734, 8187526093152662, 5, 1589408289014158030, 1281374896135345978, 1679, 7709440354899242, 8689109200773950, 9, 1336023008474211038, 907021406998447490, 718933428918993710, 9, 7984898134622910, 5, 1453965456120935490, 387017188052124446, 1006408925592950770, 1679, 7480364021446154, 8433644604982362, 8627390327653690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1851
  | decide +kernel

theorem ok_root_10_2_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.r T4_2.r T5_2.r suffix1851 = some suffix1881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_10.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.r T3_10.r T4_2.r T5_2.r ([0, 2603016747033563142, 2029620704112705542, 2949853589571494254, 0, 1499334775765639174, 918476183025967110, 1400615668909560070, 135105338388717590, 1905019415651148478, 17, 1679, 1769911000882693046, 621494191932981990, 17, 1238274874257661958, 1634758293831479662, 504302673150980102, 1247492852225053110, 8916244395581710, 693550759596437966, 1751896483099018094, 1986083190643311558, 936745564884796142, 1679, 1652817015568475210, 441349854814602110, 1026817226028385206, 2058140801618002878, 603479681645224978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1881
  | decide +kernel

theorem ok_root_10_2_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_10.v).add T4_2.v).add T5_2.v) T1_6 T2_8 T3_10 T4_2 T5_2 suffix1163 = some suffix1881 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_8 T3_10 T4_2 T5_2 suffix1164 = some suffix1881
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1234)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1176)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
            · exact ok_root_10_2_2_b0
            · exact ok_root_10_2_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1165)
            · exact ok_root_10_2_2_b2
            · exact ok_root_10_2_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1176)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1175)
            · exact ok_root_10_2_2_b4
            · exact ok_root_10_2_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1176)
            · exact ok_root_10_2_2_b6
            · exact ok_root_10_2_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1177)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1177)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1177)
            · exact ok_root_10_2_2_b8
            · exact ok_root_10_2_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1177)
            · exact ok_root_10_2_2_b10
            · exact ok_root_10_2_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1233)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1227)
            · exact ok_root_10_2_2_b12
            · exact ok_root_10_2_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1234)
            · exact ok_root_10_2_2_b14
            · exact ok_root_10_2_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1240)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1240)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1239)
            · exact ok_root_10_2_2_b16
            · exact ok_root_10_2_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1240)
            · exact ok_root_10_2_2_b18
            · exact ok_root_10_2_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1263)
            · exact ok_root_10_2_2_b20
            · exact ok_root_10_2_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
            · exact ok_root_10_2_2_b22
            · exact ok_root_10_2_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1273)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1272)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1271)
            · exact ok_root_10_2_2_b24
            · exact ok_root_10_2_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1273)
            · exact ok_root_10_2_2_b26
            · exact ok_root_10_2_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1814)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1587)
            · exact ok_root_10_2_2_b28
            · exact ok_root_10_2_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1851)
            · exact ok_root_10_2_2_b30
            · exact ok_root_10_2_2_b31

theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix1881 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_3 ([0, 3691614694917776238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_4 : run_root_10_2 T5_4 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_10 : run_root_10_2 T5_10 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2_11 : run_root_10_2 T5_11 suffix1883 = some suffix1883 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1883
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix1150 = some suffix1883 := by
  have h12 : allH [] run_root_10_2 suffix1883 = some suffix1883 := rfl
  have h11 := prepend (f := run_root_10_2) ok_root_10_2_11 h12
  have h10 := prepend (f := run_root_10_2) ok_root_10_2_10 h11
  have h9 := prepend (f := run_root_10_2) ok_root_10_2_9 h10
  have h8 := prepend (f := run_root_10_2) ok_root_10_2_8 h9
  have h7 := prepend (f := run_root_10_2) ok_root_10_2_7 h8
  have h6 := prepend (f := run_root_10_2) ok_root_10_2_6 h7
  have h5 := prepend (f := run_root_10_2) ok_root_10_2_5 h6
  have h4 := prepend (f := run_root_10_2) ok_root_10_2_4 h5
  have h3 := prepend (f := run_root_10_2) ok_root_10_2_3 h4
  have h2 := prepend (f := run_root_10_2) ok_root_10_2_2 h3
  have h1 := prepend (f := run_root_10_2) ok_root_10_2_1 h2
  have h0 := prepend (f := run_root_10_2) ok_root_10_2_0 h1
  exact h0

theorem ok_root_10_3 : run_root_10 T4_3 suffix1883 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0, 850026384129520898, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix1886 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix1886 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix1886 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix1886 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix1886 = some suffix1886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1886
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix1886 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix1888 = some suffix1893 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([3501504736252463314, 0, 3110008414864342470, 2821241289137470990, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1893
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix1893 = some suffix1894 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([3217286935457487950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1894
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1026 = some suffix1894 := by
  have h12 : allH [] run_root_10 suffix1894 = some suffix1894 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_11.v).add v.v) T1_6 T2_8 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix1894 = some suffix1894 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1894
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix1894 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([0, 3922642880410740170, 4499104169022281426, 0, 0, 13, 4607603615674974838, 3949664520956986802, 4382009956218373130, 4607893513074622726, 0, 13, 4608122601562719378, 4309952752669468346, 4607506673523418506, 4607656786412673202, 4608263179486939114, 4608566490027967514, 0, 17, 3913635251533972946, 17, 0, 4481088383600780314, 4039735268098999802, 0, 3823563585168689074, 4273923281366435546, 3985693076652992378, 4327967082073344346, 4607629569121872098, 17, 3832570157383886834, 4373002154854386122, 0, 4607663981013132746, 21, 4508109319545956146, 4607953598526507378, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

noncomputable def run_root_11_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_11.v).add T4_2.v).add v.v) T1_6 T2_8 T3_11 T4_2 v

theorem ok_root_11_2_0 : run_root_11_2 T5_0 suffix1934 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_11_2_1 : run_root_11_2 T5_1 suffix1934 = some suffix1942 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_1 ([0, 3940657807410750374, 4256183121139283282, 13, 3188555978226001698, 1392008106930728246, 591365730894669994, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1942
  | decide +kernel

theorem ok_root_11_2_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.l T4_2.l T5_2.l suffix1943 = some suffix1953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.l T4_2.l T5_2.l ([0, 13, 1, 3886614439983137826, 4409031919423889750, 13, 1, 13, 4066758484830659134, 3414299772585279494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1953
  | decide +kernel

theorem ok_root_11_2_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.l T4_2.l T5_2.r suffix1953 = some suffix1954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.l T4_2.l T5_2.r ([3969081707132551174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1954
  | decide +kernel

theorem ok_root_11_2_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.l T4_2.r T5_2.l suffix1954 = some suffix1955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.l T4_2.r T5_2.l ([2721928323891642374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1955
  | decide +kernel

theorem ok_root_11_2_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.l T4_2.r T5_2.r suffix1955 = some suffix1955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1955
  | decide +kernel

theorem ok_root_11_2_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.r T4_2.l T5_2.l suffix1955 = some suffix1956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.r T4_2.l T5_2.l ([3071991505270554918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1956
  | decide +kernel

theorem ok_root_11_2_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.r T4_2.l T5_2.r suffix1956 = some suffix1956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.r T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1956
  | decide +kernel

theorem ok_root_11_2_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.r T4_2.r T5_2.l suffix1956 = some suffix1957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.l T3_11.r T4_2.r T5_2.l ([1425068222489485478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1957
  | decide +kernel

theorem ok_root_11_2_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.r T4_2.r T5_2.r suffix1957 = some suffix1957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.l T3_11.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1957
  | decide +kernel

theorem ok_root_11_2_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.l T4_2.l T5_2.l suffix1957 = some suffix2005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.l T4_2.l T5_2.l ([0, 13, 4608307757896270302, 1, 4609059934415123754, 4006132185358217918, 4219881250083587370, 0, 13, 4607752843969660058, 13, 13, 13, 21, 13, 4608487733886968850, 13, 13, 4066758278478464730, 4607304148988011826, 3760513890867561706, 4526125475350569294, 3940657497326020434, 4517117918674101722, 13, 4255909548853846766, 4571161667992238234, 4607902188060575602, 4282931842090989266, 4607937823781577930, 4363996084957276418, 4607700023698434042, 13, 4607630209264993690, 13, 3815630527345967110, 13, 4544140636996985662, 13, 3261617678709702990, 4481679760866596786, 4608505600417912402, 13, 3807621958242784190, 13, 4365153405289080634, 13, 2956432831952717186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2005
  | decide +kernel

theorem ok_root_11_2_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.l T4_2.l T5_2.r suffix2005 = some suffix2014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.l T4_2.l T5_2.r ([0, 4608478280975335814, 1, 4608245647645745566, 3379629489727864838, 4609366685048939754, 4295179678439358470, 9, 3263609295910322982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2014
  | decide +kernel

theorem ok_root_11_2_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.l T4_2.r T5_2.l suffix2014 = some suffix2020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.l T4_2.r T5_2.l ([0, 1, 13, 13, 2065740453911605838, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2020
  | decide +kernel

theorem ok_root_11_2_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.l T4_2.r T5_2.r suffix2020 = some suffix2023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.l T4_2.r T5_2.r ([0, 1, 1463256261480439814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2023
  | decide +kernel

theorem ok_root_11_2_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.r T4_2.l T5_2.l suffix2023 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.r T4_2.l T5_2.l ([2316569840802448850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_11_2_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.r T4_2.l T5_2.r suffix2024 = some suffix2025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.r T4_2.l T5_2.r ([2830516381604111262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2025
  | decide +kernel

theorem ok_root_11_2_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.r T4_2.r T5_2.l suffix2025 = some suffix2026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_8.r T3_11.r T4_2.r T5_2.l ([664698756338082994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2026
  | decide +kernel

theorem ok_root_11_2_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.r T4_2.r T5_2.r suffix2026 = some suffix2027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_8.r T3_11.r T4_2.r T5_2.r ([1561117392093909166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2027
  | decide +kernel

theorem ok_root_11_2_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.l T4_2.l T5_2.l suffix2027 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.l T4_2.l T5_2.l ([0, 3724484239452988326, 3490297290581370338, 3832570673283286058, 3134513345619280954, 3517319185273397470, 17, 3544340442875462882, 2819261457313588466, 3089477409228440094, 17, 3463275143137281530, 2801246565172168226, 3017419055396406290, 17, 2657131316757742850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

theorem ok_root_11_2_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.l T4_2.l T5_2.r suffix2043 = some suffix2051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.l T4_2.l T5_2.r ([0, 4544138950610665702, 1, 5, 3297407629167370246, 3958670492355494922, 3499479347439562758, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2051
  | decide +kernel

theorem ok_root_11_2_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.l T4_2.r T5_2.l suffix2051 = some suffix2052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.l T4_2.r T5_2.l ([672280990859567246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2052
  | decide +kernel

theorem ok_root_11_2_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.l T4_2.r T5_2.r suffix2052 = some suffix2053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.l T4_2.r T5_2.r ([2352922639698026502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2053
  | decide +kernel

theorem ok_root_11_2_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.r T4_2.l T5_2.l suffix2053 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.r T4_2.l T5_2.l ([2431951811371648506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_11_2_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.r T4_2.l T5_2.r suffix2054 = some suffix2055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.r T4_2.l T5_2.r ([3035434298535203150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2055
  | decide +kernel

theorem ok_root_11_2_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.r T4_2.r T5_2.l suffix2055 = some suffix2056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_8.l T3_11.r T4_2.r T5_2.l ([6223079151064266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2056
  | decide +kernel

theorem ok_root_11_2_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.r T4_2.r T5_2.r suffix2056 = some suffix2056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_8.l T3_11.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2056
  | decide +kernel

theorem ok_root_11_2_2_b24_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.l suffix2057 = some suffix2058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.l ([3652427095958005474] ++ tail) = some tail from by
      intro tail
      rfl) suffix2058
  | decide +kernel

theorem ok_root_11_2_2_b24_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.r suffix2058 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.r ([0, 3814556489009923938, 4309952035595167250, 3508311993966167530, 4039736324844979070, 3706470132161898434, 4138815344043140786, 3404729210908616330, 3832570836148167834, 4201866206758791394, 4607497456347408362, 3886614602654476178, 1675, 4039736645792459058, 4607268929492781170, 3697463426668611618, 4427046187960133242, 3634412349388687298, 4012714288532743874, 3332671380907550362, 3715476885445182674, 17, 3877606411196294978, 3242599422527055642, 3562354618096919986, 3940657218111047954, 4526124654013491298, 3625405515180607506, 1675, 3805549280687090002, 4300944809907890378, 3472283162000230530, 1675] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_11_2_2_b24_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.l suffix2091 = some suffix2092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.l ([3134513817939256650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2092
  | decide +kernel

theorem ok_root_11_2_2_b24_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.r suffix2092 = some suffix2124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.r ([0, 2954369738766541670, 3171025661852868614, 1856256853552021806, 2855290512244122746, 3188556644428931182, 13, 1, 3242662099382277418, 1675, 1910616957050233622, 1911579244339552262, 3071463723346576946, 1687, 13, 1695028754061025286, 2810254172666668218, 3098484081095491854, 1837995872380322438, 1802709576414937094, 2729189396243621266, 2945361813520720590, 1720445254598836934, 1658159355405205510, 3035434445714949698, 1675, 1792951621086544782, 1675, 2882312058053256978, 1675, 1720788473471255770, 1687] ++ tail) = some tail from by
      intro tail
      rfl) suffix2124
  | decide +kernel

theorem ok_root_11_2_2_b24_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.l suffix2124 = some suffix2125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.l ([3332671625175517034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2125
  | decide +kernel

theorem ok_root_11_2_2_b24_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.r suffix2125 = some suffix2126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.r ([2981391217481815790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2126
  | decide +kernel

theorem ok_root_11_2_2_b24_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.l suffix2126 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_11_2_2_b24_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.r suffix2127 = some suffix2152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.r ([0, 13, 3116499041301979758, 13, 1, 13, 3499305506921554978, 13, 13, 13, 13, 13, 2720182188143191618, 2900325881264686122, 13, 1648519301284339718, 2936354703726282042, 2828268836469983154, 2310777614085579550, 13, 1468613282526437798, 13, 3116498937274713818, 13, 1774602969898607526] ++ tail) = some tail from by
      intro tail
      rfl) suffix2152
  | decide +kernel

theorem ok_root_11_2_2_b24_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.l suffix2152 = some suffix2153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.l ([4147823638429120738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2153
  | decide +kernel

theorem ok_root_11_2_2_b24_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.r suffix2153 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.r ([0, 4607383841132002018, 4608086750912686554, 4544140594020366906, 1675, 4562154468028660562, 4607884603722041946, 4228888594116958874, 4607858666439502202, 4607981923267509358, 21, 4481943213275356246, 4608812745709304634, 9, 9, 4607648573297859950, 4455505820545702850, 4427046161879104258, 4607743566059907650, 4111794557707598410, 1675, 4210873422581025562, 4607506268877875898, 3859593004143643282, 1675, 4607647577444826294, 4608297727859821522, 4607498636660604182, 4608425528889588666, 4607410263070375222, 9, 4544140635984379334, 4608131142830337158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_11_2_2_b24_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.l suffix2186 = some suffix2187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.l ([3090199418369267706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2187
  | decide +kernel

theorem ok_root_11_2_2_b24_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.r suffix2187 = some suffix2220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.r ([0, 3459450607021348914, 1675, 2145301116052051466, 1679, 3234173868327999714, 1687, 13, 1687, 3536737202585213626, 4456262847361456706, 2461010434359040234, 3107228653050880262, 3441915594344168314, 3470401585980765626, 13, 2615373121147057010, 1675, 1675, 2045724945333958298, 1675, 3215578910784510346, 1675, 1901469019388458890, 1687, 3590292223750577010, 1675, 2388539441388984722, 1679, 3450399426294848558, 1691, 2181206766829115938, 1679] ++ tail) = some tail from by
      intro tail
      rfl) suffix2220
  | decide +kernel

theorem ok_root_11_2_2_b24_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.l suffix2220 = some suffix2221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.l ([3616399010720631178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2221
  | decide +kernel

theorem ok_root_11_2_2_b24_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.r suffix2221 = some suffix2222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.r ([4454068634521495842] ++ tail) = some tail from by
      intro tail
      rfl) suffix2222
  | decide +kernel

theorem ok_root_11_2_2_b24_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.l suffix2222 = some suffix2223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2223
  | decide +kernel

theorem ok_root_11_2_2_b24_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.r suffix2223 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.l T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.r ([0, 13, 2848016586955641958, 13, 13, 13, 13, 13, 13, 3609119950080379690, 13, 13, 13, 9, 13, 3071463645131164154, 1687, 13, 1687, 13, 3517319792516024762, 13, 1892470615154116426, 3279148291048758366, 1691, 13, 1687, 13, 9, 13, 2145380278528846538] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_11_2_2_b24_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.l suffix2254 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.l ([3296642343294912498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_11_2_2_b24_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.r suffix2255 = some suffix2285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.l T5_2.l.r ([0, 17, 3805548559745574722, 3197563211739883290, 3490296689378731458, 17, 17, 3359692445962266226, 17, 4219879699173542074, 3431750495081343082, 1675, 17, 4021721470020397330, 3296642566205376714, 1675, 17, 17, 17, 3323663314246305386, 17, 17, 17, 17, 4003706736813877506, 3278627918856227002, 1675, 17, 17, 3463275065207146602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2285
  | decide +kernel

theorem ok_root_11_2_2_b24_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.l suffix2285 = some suffix2286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.l ([2711174808797235010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2286
  | decide +kernel

theorem ok_root_11_2_2_b24_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.r suffix2286 = some suffix2319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.l T4_2.l.r T5_2.l.r ([0, 2693160316033664418, 2882310946702238454, 1783794089479594910, 1739452198576333182, 2621102764668692050, 2765217527753114698, 1693361723314086938, 1603887156515619246, 1675, 1675, 1720629800753104042, 1675, 2738196543627216818, 1675, 1603290117086791074, 1687, 2576066515268773442, 2702166678122931242, 1693642691576972418, 1640258391277052598, 17, 2612094891322901834, 1621303837151421722, 1495686132781720326, 2720181831916480426, 1675, 1621462278653797810, 1695, 2612095513601566762, 1695, 1549246500601456282, 1687] ++ tail) = some tail from by
      intro tail
      rfl) suffix2319
  | decide +kernel

theorem ok_root_11_2_2_b24_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.l suffix2319 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_11_2_2_b24_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.r suffix2320 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.l T5_2.l.r ([0, 17, 17, 17, 3544340201753208946, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_11_2_2_b24_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.l suffix2328 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.l ([2323865386491013082] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_11_2_2_b24_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.r suffix2329 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.l.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.l T3_11.l.r T4_2.l.r T5_2.l.r ([0, 17, 2747203240556250458, 1801448079591884074, 1585275023079186934, 5, 1873505398635152318, 2702167763536603186, 1687, 1702369231101560482, 986894911817118490, 17, 2909333049682798490, 1882513112743987034, 1711376172369757498, 17, 17, 1738397435667154426, 1513217081056691094, 17, 1634813826446600462, 1648325683385984858, 1315058916176823586, 17, 17, 17, 1639318157479642738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_11_2_2_b24_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.l suffix2356 = some suffix2357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.l ([3544340605873310114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2357
  | decide +kernel

theorem ok_root_11_2_2_b24_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.r suffix2357 = some suffix2389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.l T5_2.l.r ([0, 4147822766182312682, 4607426752293759658, 3823563855365188186, 1675, 17, 4562153476038863642, 3607391133205047954, 1675, 4607339615597862150, 4608033690635021350, 4481089760806600014, 4608060276515859518, 4472082217590283574, 4607787605937327262, 4129809024093470006, 4607699954135461150, 17, 4553145864869931786, 3607390828606278266, 1675, 17, 17, 3422743329607494306, 3922642278000044698, 4472081921610784022, 4607787219801296006, 4147823027923090702, 4607725758894558438, 4607505976501316870, 3850585529692200166, 4607277518542007766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2389
  | decide +kernel

theorem ok_root_11_2_2_b24_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.l suffix2389 = some suffix2390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.l ([2720182669220059578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2390
  | decide +kernel

theorem ok_root_11_2_2_b24_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.r suffix2390 = some suffix2423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.l.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.l T4_2.l.r T5_2.l.r ([0, 1675, 1675, 1695, 1675, 2990398448598133202, 1675, 1756834862143186994, 1687, 3643781265653505118, 1675, 2288985278045493866, 1679, 3449827680483360014, 1691, 2063660177978579682, 1679, 1695, 1675, 1695, 1683, 2819261319311936018, 1695, 1567261336760756474, 1687, 3544341210959412478, 1683, 2126341111789132682, 1679, 3206571281605180654, 1691, 1892039607299193810, 1691] ++ tail) = some tail from by
      intro tail
      rfl) suffix2423
  | decide +kernel

theorem ok_root_11_2_2_b24_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.l suffix2423 = some suffix2424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.l ([3152527579615480322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2424
  | decide +kernel

theorem ok_root_11_2_2_b24_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.r suffix2424 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.l.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.l T5_2.l.r ([3544340467244288586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_11_2_2_b24_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.l suffix2425 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.l.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.l ([2062657311940733522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_11_2_2_b24_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.r suffix2426 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_8.r.r.v).add T3_11.l.r.v).add T4_2.l.r.v).add T5_2.l.r.v) T1_6.r.r T2_8.r.r T3_11.l.r T4_2.l.r T5_2.l.r ([0, 2882312048708307482, 1687, 1756711716472072418, 1687, 2855290416399993418, 3179549314181589506, 13, 1666560558425737274, 3242600516173962518, 1691, 1991453050082843442, 1687, 3134514039083863262, 3652577253815569862, 13, 1550350973622196694, 2729189369487919682, 1699, 1630311679564245370, 1687, 17, 2945361803173153338, 1783433980651760066, 1549246593652762906, 3017420105652997318, 1691, 1828874862988381178, 1691, 2936355286464973966, 3359693324144192918, 1891784520031849486, 765620702865358442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_08
