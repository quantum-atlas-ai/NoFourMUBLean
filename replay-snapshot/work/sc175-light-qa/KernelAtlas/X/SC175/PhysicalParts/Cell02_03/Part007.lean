import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_03.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_2.v).add T4_11.v).add T5_6.v) T1_2 T2_3 T3_2 T4_11 T5_6 suffix2668 = some suffix7858 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_2 T4_11 T5_6 suffix2669 = some suffix7858
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3226)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_2_11_6_b0
            · exact ok_root_2_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
            · exact ok_root_2_11_6_b2
            · exact ok_root_2_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
            · exact ok_root_2_11_6_b4
            · exact ok_root_2_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3043)
            · exact ok_root_2_11_6_b6
            · exact ok_root_2_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
            · exact ok_root_2_11_6_b8
            · exact ok_root_2_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3167)
            · exact ok_root_2_11_6_b10
            · exact ok_root_2_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
            · exact ok_root_2_11_6_b12
            · exact ok_root_2_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
            · exact ok_root_2_11_6_b14
            · exact ok_root_2_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5028)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
            · exact ok_root_2_11_6_b16
            · exact ok_root_2_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
            · exact ok_root_2_11_6_b18
            · exact ok_root_2_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4554)
            · exact ok_root_2_11_6_b20
            · exact ok_root_2_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
            · exact ok_root_2_11_6_b22
            · exact ok_root_2_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
            · exact ok_root_2_11_6_b24
            · exact ok_root_2_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5889)
            · exact ok_root_2_11_6_b26
            · exact ok_root_2_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_2_11_6_b28
            · exact ok_root_2_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
            · exact ok_root_2_11_6_b30
            · exact ok_root_2_11_6_b31

theorem ok_root_2_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_7.l suffix7859 = some suffix7866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_7.l ([0, 1310411156685577718, 1034875445175295030, 3556287230956976890, 3353124355754416994, 3619508721122073138, 3372030643016292854] ++ tail) = some tail from by
      intro tail
      rfl) suffix7866
  | decide +kernel

theorem ok_root_2_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_7.r suffix7866 = some suffix7866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7866
  | decide +kernel

theorem ok_root_2_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_7.l suffix7866 = some suffix7957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_7.l ([0, 962922138583527422, 1, 233401648467963902, 440140681862778878, 405319917469912382, 13, 3839076794873622474, 4023579244279148150, 3145171099006615550, 2532959211081707518, 3325644940246007690, 2524234416821132290, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1263, 1263, 1, 1, 619, 1263, 1, 1, 1857525707821985790, 3348861735479131222, 13, 13, 0, 13, 13, 8731952558586714, 8441681991519494, 13, 13, 13, 13, 13, 13, 1263, 1263, 1263, 1263, 1263, 1263, 619, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 3020837834110482154, 0, 13, 1, 8221788637040230, 13, 1, 1, 13, 13, 13, 13, 1263, 1263, 1263, 1, 619, 1263, 619, 2902007281776885758, 1263, 1263, 13, 13, 619, 1263, 619, 13, 2173989580903484534] ++ tail) = some tail from by
      intro tail
      rfl) suffix7957
  | decide +kernel

theorem ok_root_2_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_7.r suffix7957 = some suffix7958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_11.r T5_7.r ([3299036266295381062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7958
  | decide +kernel

theorem ok_root_2_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_7.l suffix7958 = some suffix7961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_7.l ([0, 9, 1480696847251544226] ++ tail) = some tail from by
      intro tail
      rfl) suffix7961
  | decide +kernel

theorem ok_root_2_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_7.r suffix7961 = some suffix7961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7961
  | decide +kernel

theorem ok_root_2_11_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_7.l suffix7961 = some suffix8043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_7.l ([0, 395206518169857518, 7905634966654934, 25889599011016366, 8678969581976902, 8388647601188462, 8801389169098438, 35349453459373302, 8178168014663078, 8415387128790462, 1218701471372905614, 9, 610671609948655614, 1425444730097659406, 9, 727862094706003366, 1335557670252235870, 0, 8442230867262330, 619, 8486022395763674, 619, 8925337806608930, 8670242937924498, 135104940224190954, 8609210706573986, 619, 8732106942823050, 619, 9, 619, 710458620935289482, 619, 619, 619, 135105463472470274, 1292064203305121146, 619, 477378605907621938, 619, 9, 619, 619, 1957941518555453522, 0, 619, 8239680745876814, 619, 8054928822242950, 619, 8134479448059110, 619, 7984877507505630, 619, 13, 619, 1279, 619, 8520949589613530, 619, 1279, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 2843706510213492146, 764444667628641130, 1525324134437239106, 134068220195761646, 998455660103637930] ++ tail) = some tail from by
      intro tail
      rfl) suffix8043
  | decide +kernel

theorem ok_root_2_11_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_7.r suffix8043 = some suffix8045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_11.r T5_7.r ([0, 2498012108227082594] ++ tail) = some tail from by
      intro tail
      rfl) suffix8045
  | decide +kernel

theorem ok_root_2_11_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_7.l suffix8045 = some suffix8049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_7.l ([0, 13, 2544028020469167154, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8049
  | decide +kernel

theorem ok_root_2_11_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_7.r suffix8049 = some suffix8049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8049
  | decide +kernel

theorem ok_root_2_11_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_7.l suffix8049 = some suffix8066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_7.l ([0, 0, 13, 13, 13, 1263, 13, 13, 13, 13, 13, 13, 13, 1706120995902900866, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8066
  | decide +kernel

theorem ok_root_2_11_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_7.r suffix8066 = some suffix8066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_11.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8066
  | decide +kernel

theorem ok_root_2_11_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_7.l suffix8066 = some suffix8067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_7.l ([2193248771066754858] ++ tail) = some tail from by
      intro tail
      rfl) suffix8067
  | decide +kernel

theorem ok_root_2_11_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_7.r suffix8067 = some suffix8067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8067
  | decide +kernel

theorem ok_root_2_11_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_7.l suffix8067 = some suffix8142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_7.l ([0, 405320201038707394, 9003305299406094, 8731780734835634, 8520589072288934, 8985893493840786, 0, 13, 13, 13, 18011641811057010, 8793310905858746, 279220085467904210, 13, 243191026988210546, 783623024895653594, 1661763027520713494, 619, 1238486080864982418, 243191751718524986, 1143647588461835570, 619, 612486517738026770, 191, 13, 981780722269284178, 13, 738587084456556210, 1472673475960214366, 468371008281376874, 1166428598462707018, 2481127158613750694, 0, 13, 13, 1279, 1279, 619, 1279, 619, 1279, 13, 13, 13, 1279, 1279, 619, 1279, 619, 619, 619, 619, 619, 619, 13, 13, 619, 1279, 619, 1279, 619, 619, 2610249406220704398, 207013463715437170, 1571225498229405218, 8617457370643582, 765458954556799282, 1706613576651904554, 13, 1400228064770263218, 13, 765608377328383914, 2121050475221480102, 378298620747848218, 1661647948762166658] ++ tail) = some tail from by
      intro tail
      rfl) suffix8142
  | decide +kernel

theorem ok_root_2_11_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_7.r suffix8142 = some suffix8145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_11.r T5_7.r ([0, 13, 2264445018615837970] ++ tail) = some tail from by
      intro tail
      rfl) suffix8145
  | decide +kernel

theorem ok_root_2_11_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_7.l suffix8145 = some suffix8218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_7.l ([0, 4608908446693159766, 4609166848769096474, 4028159112921291358, 4609813212722049038, 4609869853743102318, 4609232714102137326, 4123680461526396950, 0, 9, 1263, 1263, 9, 1263, 1263, 191, 191, 1263, 191, 191, 1263, 9, 1263, 1263, 191, 191, 1263, 191, 191, 1263, 191, 191, 1263, 4609294874023768238, 21, 21, 4607585944305681898, 21, 0, 21, 21, 1263, 21, 21, 1263, 1263, 21, 21, 21, 21, 4609040697410367518, 0, 21, 1263, 1263, 191, 191, 1263, 191, 191, 1263, 191, 191, 191, 1263, 21, 191, 191, 21, 191, 191, 21, 4608521539819520406] ++ tail) = some tail from by
      intro tail
      rfl) suffix8218
  | decide +kernel

theorem ok_root_2_11_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_7.r suffix8218 = some suffix8219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_11.l T5_7.r ([4608907682473944578] ++ tail) = some tail from by
      intro tail
      rfl) suffix8219
  | decide +kernel

theorem ok_root_2_11_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_7.l suffix8219 = some suffix8420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_7.l ([0, 4608634479359802950, 4607777986641266858, 3333294820692312062, 4300943934387633742, 4212195141544799786, 4607418384310528266, 0, 1263, 1, 1263, 1, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 1263, 1263, 1, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 3742498558333210118, 4510289061878631514, 4609056061052410586, 3726139730832661966, 4608537153848170898, 0, 1263, 1263, 1263, 1263, 1263, 1263, 619, 1263, 1263, 1263, 1263, 1263, 191, 1263, 619, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 619, 1263, 191, 1263, 1263, 1263, 191, 1263, 191, 1263, 4608972583225834178, 0, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 1263, 1263, 1263, 1263, 619, 1263, 619, 619, 4365232691607027122, 4553146252163016962, 21, 3994699976063654890, 4201866141538117946, 4607189858986051266, 3670441300271000522, 4003707466488170906, 0, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 21, 1263, 1263, 1263, 21, 4607478818138086050, 4607742614644557706, 0, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 191, 1263, 1263, 1263, 191, 1263, 191, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 191, 1263, 1263, 1263, 191, 1263, 191, 1263, 4608705355065993470, 0, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 4608212615361993542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8420
  | decide +kernel

theorem ok_root_2_11_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_7.r suffix8420 = some suffix8423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_11.r T5_7.r ([0, 4608327021194888658, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8423
  | decide +kernel

theorem ok_root_2_11_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_7.l suffix8423 = some suffix8432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_7.l ([0, 9, 2560756336215701066, 9, 9, 9, 3879168084698174406, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8432
  | decide +kernel

theorem ok_root_2_11_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_7.r suffix8432 = some suffix8432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8432
  | decide +kernel

theorem ok_root_2_11_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix8433 = some suffix8434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.l ([2226567044037086010] ++ tail) = some tail from by
      intro tail
      rfl) suffix8434
  | decide +kernel

theorem ok_root_2_11_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix8434 = some suffix8435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8435
  | decide +kernel

theorem ok_root_2_11_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix8435 = some suffix8436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.l ([1865760426481143606] ++ tail) = some tail from by
      intro tail
      rfl) suffix8436
  | decide +kernel

theorem ok_root_2_11_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix8436 = some suffix8437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.r ([2793075141639826566] ++ tail) = some tail from by
      intro tail
      rfl) suffix8437
  | decide +kernel

theorem ok_root_2_11_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix8437 = some suffix8438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8438
  | decide +kernel

theorem ok_root_2_11_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix8438 = some suffix8438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8438
  | decide +kernel

theorem ok_root_2_11_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix8438 = some suffix8439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.l ([1542187176767958222] ++ tail) = some tail from by
      intro tail
      rfl) suffix8439
  | decide +kernel

theorem ok_root_2_11_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix8439 = some suffix8440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.r ([2190371181380365106] ++ tail) = some tail from by
      intro tail
      rfl) suffix8440
  | decide +kernel

theorem ok_root_2_11_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix8440 = some suffix8473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.l ([0, 619, 1263, 619, 619, 619, 9, 619, 619, 191, 1263, 619, 619, 191, 9, 619, 619, 619, 1263, 619, 619, 619, 9, 619, 619, 191, 1263, 191, 619, 191, 1263, 191, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix8473
  | decide +kernel

theorem ok_root_2_11_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.r suffix8473 = some suffix8474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.r ([3964914534077766070] ++ tail) = some tail from by
      intro tail
      rfl) suffix8474
  | decide +kernel

theorem ok_root_2_11_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.l suffix8474 = some suffix8507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix8507
  | decide +kernel

theorem ok_root_2_11_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.r suffix8507 = some suffix8534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.r ([0, 1263, 1263, 619, 619, 1263, 1263, 1263, 3748371483831090482, 619, 2938838648373637838, 619, 1279, 1263, 1263, 1263, 619, 619, 3895657396155151978, 1263, 1263, 619, 1263, 619, 1263, 619, 1263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8534
  | decide +kernel

theorem ok_root_2_11_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.l suffix8534 = some suffix8535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.l ([1614939236953340378] ++ tail) = some tail from by
      intro tail
      rfl) suffix8535
  | decide +kernel

theorem ok_root_2_11_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.r suffix8535 = some suffix8536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.r ([2497327975720449842] ++ tail) = some tail from by
      intro tail
      rfl) suffix8536
  | decide +kernel

theorem ok_root_2_11_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.l suffix8536 = some suffix8569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix8569
  | decide +kernel

theorem ok_root_2_11_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.r suffix8569 = some suffix8589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.r ([0, 619, 619, 619, 619, 619, 1279, 619, 619, 1279, 619, 619, 619, 619, 3397353465112908462, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix8589
  | decide +kernel

theorem ok_root_2_11_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix8589 = some suffix8590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.l ([3544710576106785242] ++ tail) = some tail from by
      intro tail
      rfl) suffix8590
  | decide +kernel

theorem ok_root_2_11_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix8590 = some suffix8591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.l T5_7.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8591
  | decide +kernel

theorem ok_root_2_11_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix8591 = some suffix8592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.l ([3296643127105694798] ++ tail) = some tail from by
      intro tail
      rfl) suffix8592
  | decide +kernel

theorem ok_root_2_11_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix8592 = some suffix8593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_11.r.r T5_7.l.r ([3769520770286651842] ++ tail) = some tail from by
      intro tail
      rfl) suffix8593
  | decide +kernel

theorem ok_root_2_11_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix8593 = some suffix8594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8594
  | decide +kernel

theorem ok_root_2_11_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix8594 = some suffix8594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8594
  | decide +kernel

theorem ok_root_2_11_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix8594 = some suffix8595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.l ([2603801378923506710] ++ tail) = some tail from by
      intro tail
      rfl) suffix8595
  | decide +kernel

theorem ok_root_2_11_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix8595 = some suffix8595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_11.r.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8595
  | decide +kernel

theorem ok_root_2_11_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix8595 = some suffix8627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.l ([0, 191, 1263, 619, 1263, 619, 1263, 619, 619, 191, 191, 191, 619, 191, 191, 191, 619, 1263, 1263, 1263, 1263, 9, 619, 1263, 191, 191, 191, 1263, 191, 191, 191, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix8627
  | decide +kernel

theorem ok_root_2_11_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.r suffix8627 = some suffix8628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.l T5_7.l.r ([4607902144605025086] ++ tail) = some tail from by
      intro tail
      rfl) suffix8628
  | decide +kernel

theorem ok_root_2_11_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.l suffix8628 = some suffix8661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1263, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix8661
  | decide +kernel

theorem ok_root_2_11_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.r suffix8661 = some suffix8686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_11.r.r T5_7.l.r ([0, 1263, 1263, 619, 619, 1263, 1263, 619, 1263, 619, 1263, 619, 1263, 1263, 1263, 1263, 619, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263] ++ tail) = some tail from by
      intro tail
      rfl) suffix8686
  | decide +kernel

theorem ok_root_2_11_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.l suffix8686 = some suffix8687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.l ([2667788050807978042] ++ tail) = some tail from by
      intro tail
      rfl) suffix8687
  | decide +kernel

theorem ok_root_2_11_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.r suffix8687 = some suffix8688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.l T5_7.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix8688
  | decide +kernel

theorem ok_root_2_11_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.l suffix8688 = some suffix8720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix8720
  | decide +kernel

theorem ok_root_2_11_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.r suffix8720 = some suffix8721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_11.r.r T5_7.l.r ([3886896066598237986] ++ tail) = some tail from by
      intro tail
      rfl) suffix8721
  | decide +kernel

theorem ok_root_2_11_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_11.r T5_7.l suffix8432 = some suffix8721 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.l T3_2.r T4_11.r T5_7.l suffix8433 = some suffix8721
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8589)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8434)
            · exact ok_root_2_11_7_b22_b0
            · exact ok_root_2_11_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
            · exact ok_root_2_11_7_b22_b2
            · exact ok_root_2_11_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
            · exact ok_root_2_11_7_b22_b4
            · exact ok_root_2_11_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_2_11_7_b22_b6
            · exact ok_root_2_11_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8473)
            · exact ok_root_2_11_7_b22_b8
            · exact ok_root_2_11_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
            · exact ok_root_2_11_7_b22_b10
            · exact ok_root_2_11_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8535)
            · exact ok_root_2_11_7_b22_b12
            · exact ok_root_2_11_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8569)
            · exact ok_root_2_11_7_b22_b14
            · exact ok_root_2_11_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8590)
            · exact ok_root_2_11_7_b22_b16
            · exact ok_root_2_11_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
            · exact ok_root_2_11_7_b22_b18
            · exact ok_root_2_11_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
            · exact ok_root_2_11_7_b22_b20
            · exact ok_root_2_11_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
            · exact ok_root_2_11_7_b22_b22
            · exact ok_root_2_11_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8686)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8627)
            · exact ok_root_2_11_7_b22_b24
            · exact ok_root_2_11_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
            · exact ok_root_2_11_7_b22_b26
            · exact ok_root_2_11_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8687)
            · exact ok_root_2_11_7_b22_b28
            · exact ok_root_2_11_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8720)
            · exact ok_root_2_11_7_b22_b30
            · exact ok_root_2_11_7_b22_b31

theorem ok_root_2_11_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_11.r T5_7.r suffix8721 = some suffix8726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_11.r T5_7.r ([0, 4608138745378125018, 3199220937211385482, 4607532511796069474, 4607357314515039230] ++ tail) = some tail from by
      intro tail
      rfl) suffix8726
  | decide +kernel

theorem ok_root_2_11_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_7.l suffix8726 = some suffix8790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_7.l ([0, 4051920412264665094, 3826599539140739742, 3637704299241771014, 0, 191, 191, 13, 191, 191, 3317904797058183174, 191, 191, 191, 191, 191, 191, 4033211947081924614, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4114557880025378822, 13, 3309182561014497694, 4303436660578492422, 4609399600030482726, 21, 4006243670481334278, 0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 21, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4411066088422236166, 4114706770346574078, 3673425353867571206, 3961611251799154694, 4042298191015378950] ++ tail) = some tail from by
      intro tail
      rfl) suffix8790
  | decide +kernel

theorem ok_root_2_11_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_7.r suffix8790 = some suffix8791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_11.l T5_7.r ([4609786103416742310] ++ tail) = some tail from by
      intro tail
      rfl) suffix8791
  | decide +kernel

theorem ok_root_2_11_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_7.l suffix8791 = some suffix9045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_7.l ([0, 3538184445332678074, 13, 3281329733334296826, 13, 0, 191, 1263, 1263, 1263, 191, 1263, 191, 1263, 191, 13, 191, 13, 191, 1263, 191, 1263, 191, 1263, 191, 191, 191, 1263, 191, 13, 191, 1263, 191, 191, 191, 191, 4060272146707720298, 0, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 13, 1263, 1263, 13, 1263, 1263, 1263, 1263, 1263, 619, 1263, 619, 1263, 1263, 1263, 1263, 1263, 191, 1263, 1263, 1263, 3771601966525160078, 13, 13, 3056809458318943290, 13, 2831488739717318346, 13, 4609030070157689890, 4608959975973225070, 4608616628618647538, 4608660823304660242, 0, 191, 1263, 191, 1263, 191, 191, 191, 191, 191, 191, 191, 1263, 191, 191, 191, 191, 191, 1263, 191, 1263, 191, 191, 191, 191, 191, 191, 191, 1263, 191, 191, 191, 191, 0, 1263, 1263, 1263, 1263, 21, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 21, 1263, 21, 1263, 0, 1263, 1263, 1263, 1263, 191, 1263, 619, 1263, 1263, 1263, 1263, 1263, 191, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 191, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 191, 191, 1263, 1263, 0, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 1263, 3997375685816312726, 13, 3925089393694582346, 0, 191, 191, 191, 13, 191, 191, 191, 191, 191, 13, 191, 13, 191, 191, 191, 191, 191, 191, 191, 4609232337574510814, 191, 191, 191, 191, 191, 13, 191, 13, 191, 191, 191, 191, 4393428990730813446, 0, 3601094103448986938, 13, 13, 13, 191, 191, 3425330710268737266, 1263, 13, 13, 191, 13, 3182505628590728762, 13, 4203837976990459106, 4609073939515638398, 3888463149829519154, 4311731008619631842, 191, 191, 4068413723957147282, 1263, 3898155757087278202, 13, 3717853674304542322, 191, 191, 3816844939536340418, 4321151211930026774, 4609372731339800966] ++ tail) = some tail from by
      intro tail
      rfl) suffix9045
  | decide +kernel

theorem ok_root_2_11_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_7.r suffix9045 = some suffix9046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_11.r T5_7.r ([4483007979882891238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9046
  | decide +kernel

theorem ok_root_2_11_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_7.l suffix9046 = some suffix9063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_7.l ([0, 3074988235659669662, 3385726821138867626, 3745404078515679238, 1885941906575988106, 2949457746098688006, 3556489844072140806, 2066727002236252774, 3700157851566215174, 4006112217819402246, 4158935401281851398, 2947978218117550878, 3407783872223866886, 3565356730738315270, 3817127456225136646, 3065721801053990918, 3592027094348271622] ++ tail) = some tail from by
      intro tail
      rfl) suffix9063
  | decide +kernel

theorem ok_root_2_11_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_7.r suffix9063 = some suffix9064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.r T4_11.l T5_7.r ([4492763868744298502] ++ tail) = some tail from by
      intro tail
      rfl) suffix9064
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
