import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_04.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_2_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_2.v).add T5_8.v) T1_11 T2_4 T3_1 T4_2 T5_8 suffix2724 = some suffix7487 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_4 T3_1 T4_2 T5_8 suffix2725 = some suffix7487
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6420)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_1_2_8_b0
            · exact ok_root_1_2_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3380)
            · exact ok_root_1_2_8_b2
            · exact ok_root_1_2_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
            · exact ok_root_1_2_8_b4
            · exact ok_root_1_2_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
            · exact ok_root_1_2_8_b6
            · exact ok_root_1_2_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4924)
            · exact ok_root_1_2_8_b8
            · exact ok_root_1_2_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
            · exact ok_root_1_2_8_b10
            · exact ok_root_1_2_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5493)
            · exact ok_root_1_2_8_b12
            · exact ok_root_1_2_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6098)
            · exact ok_root_1_2_8_b14
            · exact ok_root_1_2_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
            · exact ok_root_1_2_8_b16
            · exact ok_root_1_2_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6552)
            · exact ok_root_1_2_8_b18
            · exact ok_root_1_2_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6568)
            · exact ok_root_1_2_8_b20
            · exact ok_root_1_2_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
            · exact ok_root_1_2_8_b22
            · exact ok_root_1_2_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6909)
            · exact ok_root_1_2_8_b24
            · exact ok_root_1_2_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7039)
            · exact ok_root_1_2_8_b26
            · exact ok_root_1_2_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_1_2_8_b28
            · exact ok_root_1_2_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_1_2_8_b30
            · exact ok_root_1_2_8_b31

theorem ok_root_1_2_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_9.l suffix7488 = some suffix7645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_9.l ([0, 879991929348849262, 1005776059600342414, 1487397172769329150, 2189452629851697150, 1604046723676352230, 2296879623077605374, 781352542667103534, 1280627578314890926, 916143872156638238, 1424346942230363590, 0, 59, 1253342097416454022, 59, 1289265341302497118, 59, 1892470107126820862, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 861933550508351126, 1140752106799275974, 59, 1181178950312689558, 59, 1802433221776297982, 59, 1811290964733980670, 59, 1005978369865072310, 59, 59, 59, 59, 59, 59, 2018606304403222526, 0, 59, 1334200182489788206, 59, 1370132222473039622, 59, 59, 59, 1955054532209348606, 59, 59, 59, 59, 59, 59, 59, 59, 59, 1217106592236851054, 969764854817627630, 1262037035377635142, 59, 1838163097594458110, 59, 1874033633616654334, 59, 59, 59, 59, 59, 59, 59, 59, 2144056466545823558, 465572802918555558, 618352142646857390, 1298271853274951678, 1991311478142767102, 1288636137004077054, 2089757617476866046, 339938206743232158, 933727261906272254, 510723148871302510, 1113444636506791670, 0, 235, 1032665707227930622, 780780796327501478, 1068580163602489310, 235, 1721394739587493886, 235, 1730261278638206974, 235, 943, 59, 943, 59, 1467, 59, 59, 235, 969632818823741438, 235, 987515327435653118, 235, 1658361842626908158, 235, 1667228381677621246, 235, 943, 235, 943, 235, 235, 235, 235, 1820482581692657662, 0, 816712836306566774, 1113506208688381878, 852662468480056894, 1158427855727751054, 1280007255698501630, 1757124606815719422, 679, 1792995134247981054, 59, 978736869792317086, 59, 1023658516831698542, 59, 59, 59, 59, 699610449960607430, 1014400620084322302, 735542489948069518, 1059322275713626078, 235, 1694091709855133694, 679, 1729962228705857534, 235, 943, 582798334977908038, 915545737546055366, 235, 1442048666768805886, 679, 1468876844925603838, 1909798505289412606] ++ tail) = some tail from by
      intro tail
      rfl) suffix7645
  | decide +kernel

theorem ok_root_1_2_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_9.r suffix7645 = some suffix7646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_9.r ([2828268834779614790] ++ tail) = some tail from by
      intro tail
      rfl) suffix7646
  | decide +kernel

theorem ok_root_1_2_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_9.l suffix7646 = some suffix7721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_9.l ([0, 1113616160086494382, 1738908422077721942, 1041971982873266962, 1568114684657413342, 1140875252857235946, 0, 1113818470183726430, 1406073058545118934, 13, 13, 1577042718307708614, 1981917886148276222, 1604037927843302966, 1999774066593869822, 59, 1280319715017805190, 1006066331064232818, 13, 59, 59, 1941711143859754222, 1819973215437057654, 996716083837775278, 1306976274611433238, 1014686501890641238, 679, 1900896978974035966, 679, 17, 59, 1172206935723773398, 888955148616870866, 1199158164743941518, 59, 59, 679, 1711807659584900870, 2296844576781929870, 1486526524293244382, 17, 1351176641876938542, 663537672980098110, 17, 0, 879604901398801910, 17, 17, 679, 1828865670270177278, 679, 17, 679, 1068597756065508910, 679, 17, 59, 1549704418387537918, 679, 1585610113053986718, 762493718959836742, 679, 17, 679, 679, 960476180695232134, 679, 17, 679, 1486689036328767486, 679, 679, 2089678564833062422, 1387548487333268186, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7721
  | decide +kernel

theorem ok_root_1_2_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_9.r suffix7721 = some suffix7722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_9.r ([2864297074246339130] ++ tail) = some tail from by
      intro tail
      rfl) suffix7722
  | decide +kernel

theorem ok_root_1_2_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.l suffix7723 = some suffix7724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.l ([2856292073779834422] ++ tail) = some tail from by
      intro tail
      rfl) suffix7724
  | decide +kernel

theorem ok_root_1_2_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.r suffix7724 = some suffix7725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.r ([3099213809133907494] ++ tail) = some tail from by
      intro tail
      rfl) suffix7725
  | decide +kernel

theorem ok_root_1_2_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.l suffix7725 = some suffix7726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.l ([2954852622511451534] ++ tail) = some tail from by
      intro tail
      rfl) suffix7726
  | decide +kernel

theorem ok_root_1_2_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.r suffix7726 = some suffix7727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.r ([3197783076649086438] ++ tail) = some tail from by
      intro tail
      rfl) suffix7727
  | decide +kernel

theorem ok_root_1_2_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.l suffix7727 = some suffix7728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.l ([3878722129653840882] ++ tail) = some tail from by
      intro tail
      rfl) suffix7728
  | decide +kernel

theorem ok_root_1_2_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.r suffix7728 = some suffix7728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7728
  | decide +kernel

theorem ok_root_1_2_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.l suffix7728 = some suffix7729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.l ([4013390562932145002] ++ tail) = some tail from by
      intro tail
      rfl) suffix7729
  | decide +kernel

theorem ok_root_1_2_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.r suffix7729 = some suffix7729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7729
  | decide +kernel

theorem ok_root_1_2_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.l suffix7729 = some suffix7762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.l ([0, 59, 2828822107199467518, 59, 59, 59, 9, 59, 3643911019131215326, 59, 59, 59, 59, 59, 59, 59, 59, 59, 2738785213300920318, 59, 2756632589097095166, 819, 3661977988040400478, 59, 3688832554526531158, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix7762
  | decide +kernel

theorem ok_root_1_2_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.r suffix7762 = some suffix7763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.r ([3306379245963914886] ++ tail) = some tail from by
      intro tail
      rfl) suffix7763
  | decide +kernel

theorem ok_root_1_2_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.l suffix7763 = some suffix7796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 3724685678793203126, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 2837328118214578174, 59, 3724703099180555846, 59, 3769589639182343726, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix7796
  | decide +kernel

theorem ok_root_1_2_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.r suffix7796 = some suffix7797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.r ([3458833473822543318] ++ tail) = some tail from by
      intro tail
      rfl) suffix7797
  | decide +kernel

theorem ok_root_1_2_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.l suffix7797 = some suffix7822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.l ([0, 819, 819, 9, 59, 819, 59, 59, 819, 819, 9, 819, 9, 819, 4382482679207902382, 819, 819, 59, 819, 59, 59, 819, 819, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix7822
  | decide +kernel

theorem ok_root_1_2_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.r suffix7822 = some suffix7823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.r ([4175792407494212610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7823
  | decide +kernel

theorem ok_root_1_2_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.l suffix7823 = some suffix7854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.l ([0, 59, 9, 4607715308478659274, 9, 9, 9, 59, 59, 59, 59, 59, 9, 59, 9, 4598769441424014130, 4445374795856354454, 4607697578987862754, 4517282907852561542, 4608207314648791410, 9, 4608154615475534130, 9, 59, 59, 59, 59, 59, 4590192881829935442, 59, 4608136980365039898] ++ tail) = some tail from by
      intro tail
      rfl) suffix7854
  | decide +kernel

theorem ok_root_1_2_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.r suffix7854 = some suffix7855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.r ([4373396886346480498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7855
  | decide +kernel

theorem ok_root_1_2_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.l suffix7855 = some suffix7856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.l ([2756886962906042366] ++ tail) = some tail from by
      intro tail
      rfl) suffix7856
  | decide +kernel

theorem ok_root_1_2_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.r suffix7856 = some suffix7857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.r ([3134784934446362622] ++ tail) = some tail from by
      intro tail
      rfl) suffix7857
  | decide +kernel

theorem ok_root_1_2_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.l suffix7857 = some suffix7858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.l ([2864296449912364918] ++ tail) = some tail from by
      intro tail
      rfl) suffix7858
  | decide +kernel

theorem ok_root_1_2_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.r suffix7858 = some suffix7859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.r ([3125505271366790814] ++ tail) = some tail from by
      intro tail
      rfl) suffix7859
  | decide +kernel

theorem ok_root_1_2_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.l suffix7859 = some suffix7860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.l ([4274598211743522190] ++ tail) = some tail from by
      intro tail
      rfl) suffix7860
  | decide +kernel

theorem ok_root_1_2_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.r suffix7860 = some suffix7860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7860
  | decide +kernel

theorem ok_root_1_2_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.l suffix7860 = some suffix7861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.l ([4328149221325667510] ++ tail) = some tail from by
      intro tail
      rfl) suffix7861
  | decide +kernel

theorem ok_root_1_2_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.r suffix7861 = some suffix7861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7861
  | decide +kernel

theorem ok_root_1_2_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.l suffix7861 = some suffix7894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.l ([0, 235, 2657746705375858686, 235, 2675594089770348542, 235, 3733903468884385510, 235, 3760749256457363166, 59, 235, 59, 59, 59, 819, 59, 59, 235, 235, 235, 2612561167073497086, 235, 3832815311580929918, 235, 3850645120986013558, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix7894
  | decide +kernel

theorem ok_root_1_2_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.r suffix7894 = some suffix7895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.r ([3252062856449421310] ++ tail) = some tail from by
      intro tail
      rfl) suffix7895
  | decide +kernel

theorem ok_root_1_2_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.l suffix7895 = some suffix7928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.l ([0, 59, 2711447050794733566, 679, 2756289618887831550, 4030832957697138262, 3796611022198234830, 679, 3769519158852927086, 59, 59, 59, 59, 59, 59, 59, 59, 235, 2648405340594802686, 679, 2693256696190980094, 235, 3805547706797383422, 679, 3733490241742634606, 59, 235, 59, 2693230273661186046, 59, 235, 59, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix7928
  | decide +kernel

theorem ok_root_1_2_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.r suffix7928 = some suffix7929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.r ([3278627409798942318] ++ tail) = some tail from by
      intro tail
      rfl) suffix7929
  | decide +kernel

theorem ok_root_1_2_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.l suffix7929 = some suffix7962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.l ([0, 819, 4481605533647666446, 819, 4544480075289943294, 819, 9, 819, 4607978676091353842, 235, 819, 59, 819, 819, 819, 819, 819, 235, 4589612493671759150, 235, 4598479084329106694, 819, 4590078420750146298, 4428234707682769258, 4607996139596126922, 235, 235, 235, 235, 235, 819, 235, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix7962
  | decide +kernel

theorem ok_root_1_2_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.r suffix7962 = some suffix7963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.r ([4607697295209520526] ++ tail) = some tail from by
      intro tail
      rfl) suffix7963
  | decide +kernel

theorem ok_root_1_2_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.l suffix7963 = some suffix7996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.l ([0, 4607767681536351034, 4598356213778873574, 679, 4607257963046886582, 4608215990633699682, 4607899597220584122, 4608154512530512170, 4607829314434448018, 59, 59, 59, 59, 819, 4599208765625973066, 679, 4608136885993167130, 4607767527085300530, 4607354462489541854, 679, 4607240233581264054, 4518196749067458882, 4607908281795435162, 4608154400995555618, 4607829211497814650, 235, 4607776314630331154, 679, 4607662102901922530, 819, 4500191146659404082, 679, 4599138397057898778] ++ tail) = some tail from by
      intro tail
      rfl) suffix7996
  | decide +kernel

theorem ok_root_1_2_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.r suffix7996 = some suffix7997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.r ([4607205169468243070] ++ tail) = some tail from by
      intro tail
      rfl) suffix7997
  | decide +kernel

theorem ok_root_1_2_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_9.l suffix7722 = some suffix7997 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.r T4_2.l T5_9.l suffix7723 = some suffix7997
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7855)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
            · exact ok_root_1_2_9_b4_b0
            · exact ok_root_1_2_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7726)
            · exact ok_root_1_2_9_b4_b2
            · exact ok_root_1_2_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7728)
            · exact ok_root_1_2_9_b4_b4
            · exact ok_root_1_2_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7729)
            · exact ok_root_1_2_9_b4_b6
            · exact ok_root_1_2_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
            · exact ok_root_1_2_9_b4_b8
            · exact ok_root_1_2_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
            · exact ok_root_1_2_9_b4_b10
            · exact ok_root_1_2_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
            · exact ok_root_1_2_9_b4_b12
            · exact ok_root_1_2_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7854)
            · exact ok_root_1_2_9_b4_b14
            · exact ok_root_1_2_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7861)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7856)
            · exact ok_root_1_2_9_b4_b16
            · exact ok_root_1_2_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7858)
            · exact ok_root_1_2_9_b4_b18
            · exact ok_root_1_2_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7860)
            · exact ok_root_1_2_9_b4_b20
            · exact ok_root_1_2_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7861)
            · exact ok_root_1_2_9_b4_b22
            · exact ok_root_1_2_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7894)
            · exact ok_root_1_2_9_b4_b24
            · exact ok_root_1_2_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7928)
            · exact ok_root_1_2_9_b4_b26
            · exact ok_root_1_2_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_1_2_9_b4_b28
            · exact ok_root_1_2_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_1_2_9_b4_b30
            · exact ok_root_1_2_9_b4_b31

theorem ok_root_1_2_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_9.r suffix7997 = some suffix7998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_9.r ([3850725505593290022] ++ tail) = some tail from by
      intro tail
      rfl) suffix7998
  | decide +kernel

theorem ok_root_1_2_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_9.l suffix7998 = some suffix8118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_9.l ([0, 3026426779342527662, 4130044666420427450, 0, 59, 2927347445814366062, 2792239761935986310, 2927347458791567078, 3976843114252352670, 3760591399229373854, 4021773651899120710, 3787533909490990438, 59, 59, 59, 2972383532500504062, 59, 59, 59, 4093778383622175750, 679, 2855289774592831374, 679, 2855289791865007878, 679, 3769519356396240358, 679, 3733490636778929534, 59, 59, 59, 2891318631976242758, 59, 59, 59, 679, 3341678431605476314, 2067477153145943234, 3251606568209115762, 4517687816523609962, 4391015813033532026, 4445419631825384938, 4138814620808370514, 2819260677413158190, 4147821038270282618, 0, 679, 2783232086208212902, 679, 17, 679, 3724483265784225270, 679, 679, 59, 59, 679, 679, 59, 59, 679, 679, 679, 2729188787759927214, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 3170541233893125206, 0, 679, 679, 679, 679, 679, 679, 679, 679, 17, 0, 679, 4589173316119387262, 679, 4517115868210920494, 679, 4607767819143002730, 59, 59, 679, 679, 679, 4608084203974613234, 679, 679, 679, 4562151615443688566, 679, 679, 4607758937284827738, 679, 679, 679, 679, 679, 679, 679, 679, 4237893013889309426, 4364178367340083002, 3994699072374610394] ++ tail) = some tail from by
      intro tail
      rfl) suffix8118
  | decide +kernel

theorem ok_root_1_2_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_9.r suffix8118 = some suffix8119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_9.r ([3377707031823436242] ++ tail) = some tail from by
      intro tail
      rfl) suffix8119
  | decide +kernel

theorem ok_root_1_2_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l suffix8120 = some suffix8121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l ([826880983188904794] ++ tail) = some tail from by
      intro tail
      rfl) suffix8121
  | decide +kernel

theorem ok_root_1_2_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r suffix8121 = some suffix8122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r ([1227103266869878078] ++ tail) = some tail from by
      intro tail
      rfl) suffix8122
  | decide +kernel

theorem ok_root_1_2_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l suffix8122 = some suffix8123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l ([853621243440896586] ++ tail) = some tail from by
      intro tail
      rfl) suffix8123
  | decide +kernel

theorem ok_root_1_2_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r suffix8123 = some suffix8124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r ([1325786720385809502] ++ tail) = some tail from by
      intro tail
      rfl) suffix8124
  | decide +kernel

theorem ok_root_1_2_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l suffix8124 = some suffix8157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix8157
  | decide +kernel

theorem ok_root_1_2_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r suffix8157 = some suffix8185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r ([0, 1244625169658863214, 1539, 1467, 59, 1539, 5, 59, 1539, 59, 59, 1539, 943, 1406323747417808878, 943, 1442233797164335046, 1467, 1467, 59, 2045354974419152894, 943, 943, 943, 943, 943, 1467, 59, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix8185
  | decide +kernel

theorem ok_root_1_2_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l suffix8185 = some suffix8218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix8218
  | decide +kernel

theorem ok_root_1_2_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.r suffix8218 = some suffix8251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.r ([0, 59, 1539, 1539, 1539, 59, 1539, 59, 1539, 59, 1539, 59, 1539, 59, 1539, 59, 1539, 943, 1539, 1539, 1539, 59, 1539, 59, 1539, 59, 943, 59, 1539, 59, 943, 59, 1539] ++ tail) = some tail from by
      intro tail
      rfl) suffix8251
  | decide +kernel

theorem ok_root_1_2_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.l suffix8251 = some suffix8252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.l ([1079425258089355610] ++ tail) = some tail from by
      intro tail
      rfl) suffix8252
  | decide +kernel

theorem ok_root_1_2_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.r suffix8252 = some suffix8253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8253
  | decide +kernel

theorem ok_root_1_2_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.l suffix8253 = some suffix8254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.l ([863182545460664362] ++ tail) = some tail from by
      intro tail
      rfl) suffix8254
  | decide +kernel

theorem ok_root_1_2_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.r suffix8254 = some suffix8255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.r ([1272315228398295730] ++ tail) = some tail from by
      intro tail
      rfl) suffix8255
  | decide +kernel

theorem ok_root_1_2_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.l suffix8255 = some suffix8285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix8285
  | decide +kernel

theorem ok_root_1_2_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.r suffix8285 = some suffix8301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.r ([0, 943, 1539, 59, 1539, 59, 943, 943, 943, 943, 943, 59, 943, 943, 59, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix8301
  | decide +kernel

theorem ok_root_1_2_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.l suffix8301 = some suffix8334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix8334
  | decide +kernel

theorem ok_root_1_2_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.r suffix8334 = some suffix8366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.r ([0, 59, 1539, 59, 1539, 59, 1539, 59, 1539, 1539, 1539, 1539, 59, 1539, 59, 1539, 59, 943, 59, 943, 59, 943, 59, 59, 943, 943, 943, 943, 59, 943, 59, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix8366
  | decide +kernel

theorem ok_root_1_2_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l suffix8366 = some suffix8367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l ([529581689278569590] ++ tail) = some tail from by
      intro tail
      rfl) suffix8367
  | decide +kernel

theorem ok_root_1_2_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r suffix8367 = some suffix8368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r ([970309998506679878] ++ tail) = some tail from by
      intro tail
      rfl) suffix8368
  | decide +kernel

theorem ok_root_1_2_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l suffix8368 = some suffix8369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l ([430203713832090546] ++ tail) = some tail from by
      intro tail
      rfl) suffix8369
  | decide +kernel

theorem ok_root_1_2_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r suffix8369 = some suffix8370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r ([987884807113760182] ++ tail) = some tail from by
      intro tail
      rfl) suffix8370
  | decide +kernel

theorem ok_root_1_2_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l suffix8370 = some suffix8403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l ([0, 59, 943, 59, 59, 59, 59, 59, 59, 59, 943, 59, 59, 59, 59, 59, 59, 235, 235, 235, 943, 235, 235, 59, 235, 235, 943, 235, 943, 235, 235, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix8403
  | decide +kernel

theorem ok_root_1_2_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r suffix8403 = some suffix8436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r ([0, 943, 943, 943, 943, 943, 1467, 943, 943, 943, 943, 943, 943, 943, 943, 59, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943, 943] ++ tail) = some tail from by
      intro tail
      rfl) suffix8436
  | decide +kernel

theorem ok_root_1_2_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l suffix8436 = some suffix8469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 235, 943, 943, 943, 59, 59, 59, 59, 59, 943, 59, 943, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix8469
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
