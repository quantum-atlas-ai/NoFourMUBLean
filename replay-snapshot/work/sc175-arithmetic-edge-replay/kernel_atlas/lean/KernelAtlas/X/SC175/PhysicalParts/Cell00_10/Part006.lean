import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_10.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_0 T2_10 T3_1 T4_8 T5_7 suffix2214 = some suffix6907 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_10 T3_1 T4_8 T5_7 suffix2215 = some suffix6907
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2358)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2357)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2625)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4688)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5563)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5987)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6418)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix6907 = some suffix6916 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_8 ([0, 2109523016926210930, 1515390913573195166, 6053433118587770, 0, 6397124202765266, 21, 6301096946621026, 5842849748123126] ++ tail) = some tail from by
      intro tail
      rfl) suffix6916
  | decide +kernel

theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix6916 = some suffix6916 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6916
  | decide +kernel

theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix6916 = some suffix6916 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6916
  | decide +kernel

theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix6916 = some suffix6916 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6916
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix353 = some suffix6916 := by
  have h12 : allH [] run_root_1_8 suffix6916 = some suffix6916 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

theorem ok_root_1_9 : run_root_1 T4_9 suffix6916 = some suffix6967 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 4242106917524085338, 0, 2579883165612485450, 3682913015848725130, 9, 0, 0, 3710945340128500990, 3301135121436032654, 4196823441808039022, 3620829332303650254, 3283085443587374990, 0, 2733250362211205118, 0, 2039715144658218070, 1265025691546291630, 503452029174803306, 7761435743341514, 2075409664372853830, 1498878560505392502, 845527534143130498, 124846229626473590, 0, 296690276320333654, 7409463701949298, 791734271351213798, 7418293819247670, 7171909153164250, 0, 3327620539300699502, 3084417084156890870, 9, 2994002185715928686, 0, 0, 2138196159185726510, 1687757031611682118, 9, 557033309560728686, 9, 9, 9, 0, 1142737888046591646, 7427132467772702, 7145546350369958, 1453283892066143830, 367635826016775502, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6967
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix6967 = some suffix6969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([2993828085113036182, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6969
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix6969 = some suffix6970 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([16276326059515902] ++ tail) = some tail from by
      intro tail
      rfl) suffix6970
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix46 = some suffix6970 := by
  have h12 : allH [] run_root_1 suffix6970 = some suffix6970 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add v.v) T1_0 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix6970 = some suffix6971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([7514588465834754] ++ tail) = some tail from by
      intro tail
      rfl) suffix6971
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix6971 = some suffix7009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 1281293524753346558, 2128015007930805318, 1226583642598477822, 0, 7680295934427086, 7812409954536542, 0, 1974584207589072430, 1236574093012524694, 1731891445531524166, 1316874579744657406, 295287385668620286, 70434014802341534, 1767305151693606382, 925738977563848158, 0, 8062873519398598, 881493796439186322, 7637312039824646, 7813791554137158, 8090585926453682, 7118386347920774, 21, 0, 753872464607555582, 6969693724339910, 997005700693651454, 6987856457420534, 21, 474579795273306110, 6935183921589670, 0, 21, 7523907949210506, 21, 0, 8063768595568762] ++ tail) = some tail from by
      intro tail
      rfl) suffix7009
  | decide +kernel

noncomputable def run_root_2_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add T4_2.v).add v.v) T1_0 T2_10 T3_2 T4_2 v

theorem ok_root_2_2_0 : run_root_2_2 T5_0 suffix7009 = some suffix7009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7009
  | decide +kernel

theorem ok_root_2_2_1 : run_root_2_2 T5_1 suffix7009 = some suffix7009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7009
  | decide +kernel

theorem ok_root_2_2_2 : run_root_2_2 T5_2 suffix7009 = some suffix7009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7009
  | decide +kernel

theorem ok_root_2_2_3 : run_root_2_2 T5_3 suffix7009 = some suffix7009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7009
  | decide +kernel

theorem ok_root_2_2_4 : run_root_2_2 T5_4 suffix7009 = some suffix7014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_4 ([0, 2928687587255254326, 2224784729023426438, 2630109665071541822, 3170540891272694562] ++ tail) = some tail from by
      intro tail
      rfl) suffix7014
  | decide +kernel

theorem ok_root_2_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.l T4_2.l T5_5.l suffix7015 = some suffix7018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.l T4_2.l T5_5.l ([0, 2181010094755569662, 1497166033565655038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7018
  | decide +kernel

theorem ok_root_2_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.l T4_2.l T5_5.r suffix7018 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.l T4_2.l T5_5.r ([1052434944257924310] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_2_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.l T4_2.r T5_5.l suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_2_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.l T4_2.r T5_5.r suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_2_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.r T4_2.l T5_5.l suffix7019 = some suffix7034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.r T4_2.l T5_5.l ([0, 2784800165590588998, 2344062441593241078, 2811971971245718646, 2515226547552173018, 3352587188926675674, 2325064190528897022, 1533186510402813950, 3535805511377027070, 2973879891180510590, 2496421419793063366, 1929574470745791822, 3441565033823903198, 3136027696430054462, 1956253527688019350] ++ tail) = some tail from by
      intro tail
      rfl) suffix7034
  | decide +kernel

theorem ok_root_2_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.r T4_2.l T5_5.r suffix7034 = some suffix7048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.r T4_2.l T5_5.r ([0, 1768357793200339982, 2011588181564062226, 1462856855511365570, 5, 475992255392382582, 8361130547960674, 2425311550550653658, 908382757242010538, 71764059963258970, 2596562934159112530, 2065991150711305906, 1173225146462797174, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7048
  | decide +kernel

theorem ok_root_2_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.r T4_2.r T5_5.l suffix7048 = some suffix7050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.r T4_2.r T5_5.l ([0, 3797880293495249554] ++ tail) = some tail from by
      intro tail
      rfl) suffix7050
  | decide +kernel

theorem ok_root_2_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.r T4_2.r T5_5.r suffix7050 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.r T4_2.r T5_5.r ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.l T4_2.l T5_5.l suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.l T4_2.l T5_5.r suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.l T4_2.r T5_5.l suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.l T4_2.r T5_5.r suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.r T4_2.l T5_5.l suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.r T4_2.l T5_5.r suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.r T4_2.r T5_5.l suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.r T4_2.r T5_5.r suffix7052 = some suffix7052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7052
  | decide +kernel

theorem ok_root_2_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.l T4_2.l T5_5.l suffix7052 = some suffix7056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.l T4_2.l T5_5.l ([0, 1622441506665639934, 780971720510648318, 2198843362519490558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7056
  | decide +kernel

theorem ok_root_2_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.l T4_2.l T5_5.r suffix7056 = some suffix7057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.l T4_2.l T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7057
  | decide +kernel

theorem ok_root_2_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.l T4_2.r T5_5.l suffix7057 = some suffix7058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.l T4_2.r T5_5.l ([2819258081084436174] ++ tail) = some tail from by
      intro tail
      rfl) suffix7058
  | decide +kernel

theorem ok_root_2_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.l T4_2.r T5_5.r suffix7058 = some suffix7058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7058
  | decide +kernel

theorem ok_root_2_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.r T4_2.l T5_5.l suffix7058 = some suffix7224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.r T4_2.l T5_5.l ([0, 1703449562916114430, 14875968816119806, 2837555253970296830, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 1919517298023624702, 0, 211, 211, 115, 211, 115, 211, 115, 115, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 115, 211, 211, 211, 211, 211, 211, 211, 211, 211, 3071558231289782270, 0, 115, 211, 115, 211, 115, 115, 115, 115, 211, 211, 211, 211, 211, 211, 211, 115, 211, 211, 211, 115, 115, 15, 115, 211, 211, 211, 211, 211, 211, 211, 211, 1235414417482395494, 2288512592843906894, 1158470741094428670, 5715530152021814, 2188949935089848318, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 1325007612158029822, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 15, 211, 211, 211, 211, 211, 2350904097489956862, 0, 211, 211, 15, 211, 15, 15, 15, 15, 211, 211, 211, 211, 211, 211, 211, 211, 15, 211, 15, 15, 15, 15, 15, 15, 211, 211, 211, 211, 211, 211, 211, 211, 528261981336358910, 1576724834676494334] ++ tail) = some tail from by
      intro tail
      rfl) suffix7224
  | decide +kernel

theorem ok_root_2_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.r T4_2.l T5_5.r suffix7224 = some suffix7375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.r T4_2.l T5_5.r ([0, 7329200128912734, 21, 0, 211, 211, 211, 211, 211, 211, 674414050896624202, 0, 211, 1427, 211, 211, 211, 1427, 211, 211, 211, 211, 211, 1427, 1427, 211, 211, 211, 211, 211, 211, 1427, 211, 211, 211, 211, 211, 211, 1427, 211, 211, 8037612303132874, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 0, 211, 1427, 211, 1427, 211, 211, 211, 1427, 211, 211, 211, 6732181014781750, 21, 1379572306250038974, 466572674961767370, 21, 0, 211, 211, 211, 211, 211, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 21, 0, 211, 211, 211, 211, 211, 211, 15, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 15, 211, 15, 211, 211, 211, 211, 211, 211, 211, 0, 211, 211, 211, 211, 211, 211, 211, 6723708112948598, 158886998633062398, 7057139754232674] ++ tail) = some tail from by
      intro tail
      rfl) suffix7375
  | decide +kernel

theorem ok_root_2_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.r T4_2.r T5_5.l suffix7375 = some suffix7425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.r T4_2.r T5_5.l ([0, 3706467721537699414, 3508985812798225726, 3805547355264417198, 0, 211, 211, 115, 211, 211, 211, 211, 211, 115, 211, 211, 211, 211, 211, 4202460990609734306, 17, 1202466755805191330, 3152526371891875198, 0, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 15, 15, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 3832568640531848074, 2738195222980877894] ++ tail) = some tail from by
      intro tail
      rfl) suffix7425
  | decide +kernel

theorem ok_root_2_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.r T4_2.r T5_5.r suffix7425 = some suffix7477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.r T4_2.r T5_5.r ([0, 2902130161568012906, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 2587845758094530082, 5, 635611071385696834, 0, 211, 211, 211, 15, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 15, 15, 15, 211, 211, 211, 211, 211, 211, 0, 211, 211, 211, 211, 211, 0, 211, 211, 2053797046191652622, 1051187114147838770] ++ tail) = some tail from by
      intro tail
      rfl) suffix7477
  | decide +kernel

theorem ok_root_2_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.l T4_2.l T5_5.l suffix7477 = some suffix7477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7477
  | decide +kernel

theorem ok_root_2_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.l T4_2.l T5_5.r suffix7477 = some suffix7477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7477
  | decide +kernel

theorem ok_root_2_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.l T4_2.r T5_5.l suffix7477 = some suffix7477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7477
  | decide +kernel

theorem ok_root_2_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.l T4_2.r T5_5.r suffix7477 = some suffix7477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7477
  | decide +kernel

theorem ok_root_2_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.r T4_2.l T5_5.l suffix7477 = some suffix7477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7477
  | decide +kernel

theorem ok_root_2_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.r T4_2.l T5_5.r suffix7477 = some suffix7478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.r T4_2.l T5_5.r ([6740523061943234] ++ tail) = some tail from by
      intro tail
      rfl) suffix7478
  | decide +kernel

theorem ok_root_2_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.r T4_2.r T5_5.l suffix7478 = some suffix7478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7478
  | decide +kernel

theorem ok_root_2_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.r T4_2.r T5_5.r suffix7478 = some suffix7478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7478
  | decide +kernel

theorem ok_root_2_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add T4_2.v).add T5_5.v) T1_0 T2_10 T3_2 T4_2 T5_5 suffix7014 = some suffix7478 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_10 T3_2 T4_2 T5_5 suffix7015 = some suffix7478
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7018)
            · exact ok_root_2_2_5_b0
            · exact ok_root_2_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
            · exact ok_root_2_2_5_b2
            · exact ok_root_2_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7034)
            · exact ok_root_2_2_5_b4
            · exact ok_root_2_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7050)
            · exact ok_root_2_2_5_b6
            · exact ok_root_2_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b8
            · exact ok_root_2_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b10
            · exact ok_root_2_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b12
            · exact ok_root_2_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b14
            · exact ok_root_2_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7056)
            · exact ok_root_2_2_5_b16
            · exact ok_root_2_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
            · exact ok_root_2_2_5_b18
            · exact ok_root_2_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7224)
            · exact ok_root_2_2_5_b20
            · exact ok_root_2_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
            · exact ok_root_2_2_5_b22
            · exact ok_root_2_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_2_2_5_b24
            · exact ok_root_2_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_2_2_5_b26
            · exact ok_root_2_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_2_2_5_b28
            · exact ok_root_2_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
            · exact ok_root_2_2_5_b30
            · exact ok_root_2_2_5_b31

theorem ok_root_2_2_6 : run_root_2_2 T5_6 suffix7478 = some suffix7482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_6 ([0, 8704470317791138, 7777887477295074, 350137870058518090] ++ tail) = some tail from by
      intro tail
      rfl) suffix7482
  | decide +kernel

theorem ok_root_2_2_7 : run_root_2_2 T5_7 suffix7482 = some suffix7482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7482
  | decide +kernel

theorem ok_root_2_2_8 : run_root_2_2 T5_8 suffix7482 = some suffix7482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7482
  | decide +kernel

theorem ok_root_2_2_9 : run_root_2_2 T5_9 suffix7482 = some suffix7482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7482
  | decide +kernel

theorem ok_root_2_2_10 : run_root_2_2 T5_10 suffix7482 = some suffix7482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7482
  | decide +kernel

theorem ok_root_2_2_11 : run_root_2_2 T5_11 suffix7482 = some suffix7482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7482
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix7009 = some suffix7482 := by
  have h12 : allH [] run_root_2_2 suffix7482 = some suffix7482 := rfl
  have h11 := prepend (f := run_root_2_2) ok_root_2_2_11 h12
  have h10 := prepend (f := run_root_2_2) ok_root_2_2_10 h11
  have h9 := prepend (f := run_root_2_2) ok_root_2_2_9 h10
  have h8 := prepend (f := run_root_2_2) ok_root_2_2_8 h9
  have h7 := prepend (f := run_root_2_2) ok_root_2_2_7 h8
  have h6 := prepend (f := run_root_2_2) ok_root_2_2_6 h7
  have h5 := prepend (f := run_root_2_2) ok_root_2_2_5 h6
  have h4 := prepend (f := run_root_2_2) ok_root_2_2_4 h5
  have h3 := prepend (f := run_root_2_2) ok_root_2_2_3 h4
  have h2 := prepend (f := run_root_2_2) ok_root_2_2_2 h3
  have h1 := prepend (f := run_root_2_2) ok_root_2_2_1 h2
  have h0 := prepend (f := run_root_2_2) ok_root_2_2_0 h1
  exact h0

theorem ok_root_2_3 : run_root_2 T4_3 suffix7482 = some suffix7484 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7484
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix7484 = some suffix7485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([3598582818942077890] ++ tail) = some tail from by
      intro tail
      rfl) suffix7485
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix7485 = some suffix7486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7486
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix7486 = some suffix7486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7486
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix7486 = some suffix7495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([3843342160912273414, 0, 2218948993875959814, 1, 0, 52322050001334846, 637069293489336326, 6098856290358882, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7495
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix7495 = some suffix7606 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([3673594044919104914, 0, 729142574782067174, 1300329558216485026, 2066051222694245698, 1408249258778701830, 701496746470413698, 1876535907125645318, 1795373828125206410, 0, 0, 6811806902638338, 6626865820448826, 7022826807810282, 6829158444407122, 6978940651657538, 6767662985247138, 0, 7268837925009962, 6925541973158442, 0, 340561636378393466, 0, 6556952435438866, 6415940161263346, 6847034048198530, 6679728101759074, 6407504627635602, 5, 6759158857979890, 6583048278907066, 6187869135573582, 6099530206025002, 6592162426287506, 6459980621690642, 5950460422722302, 5879730901022098, 6451502121563682, 6310532855822202, 0, 6345399685396482, 6591638465059050, 6477366481320242, 6072918563329738, 6389457342478330, 21, 5, 6231213500364874, 6187121449916626, 0, 7084416504625426, 6899561405741410, 7049309244856698, 6846853424503234, 7101888234347162, 6899836292249490, 6732538927364186, 7163589868853498, 6969938664364370, 6803147812370450, 6635850497816770, 7128473981417858, 6926026734229954, 6627028777539722, 0, 21, 6723613867743714, 6635661787576538, 21, 21, 21, 6530185880099114, 6468518873831786, 6793991084440034, 21, 6565378925967586, 6899708055623066, 6679548165994450, 6917136755890154, 6767444520585426, 0, 6697671913281626, 5, 6310850381616802, 6161085081556954, 0, 6064173581998242, 0, 7040607389497842, 6802950096869922, 9, 6732864770463890, 6547966734440746, 7119763494205970, 6890919474469434, 6715375386867994, 6477683713489306, 6873412910996170, 0, 6662109810260538, 6424701382687114, 6336646130907586, 6732486993418834, 6626848195869274, 6319225458432498, 6688575059081930, 6591672774318458, 0, 6424079442688386, 21, 6309970239879914] ++ tail) = some tail from by
      intro tail
      rfl) suffix7606
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix7606 = some suffix7613 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0, 7251490342177506, 6881758933813914, 736702584805399490, 6741231173491726, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7613
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix7613 = some suffix7613 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7613
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix7613 = some suffix7613 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7613
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix6970 = some suffix7613 := by
  have h12 : allH [] run_root_2 suffix7613 = some suffix7613 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_10.v).add T3_3.v).add v.v) T1_0 T2_10 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix7613 = some suffix7613 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7613
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix7613 = some suffix7653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 2289784843759971242, 0, 0, 9, 1524656361511250898, 9, 0, 1516290770241517922, 539230262097021546, 8434234258540482, 1282130892724930658, 143982907385615506, 9, 2020852992620561762, 0, 1551010036025822734, 538377779807473070, 9, 1272402894878083994, 915906376223960894, 87991713181224350, 772486079756971022, 0, 7682799706540746, 8003419765975138, 314024914919377218, 8329510401656410, 7172831673118070, 7480507530668722, 61647414877612498, 7977555698943874, 2191304001031841930, 1133851519107278018, 0, 8715417329120450, 1089685734941143046, 7967913540339338, 8795969423741022, 7984827516188170] ++ tail) = some tail from by
      intro tail
      rfl) suffix7653
  | decide +kernel

noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_3.v).add T4_2.v).add v.v) T1_0 T2_10 T3_3 T4_2 v

theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix7653 = some suffix7653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7653
  | decide +kernel

theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix7653 = some suffix7653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7653
  | decide +kernel

theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix7653 = some suffix7653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7653
  | decide +kernel

theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix7653 = some suffix7653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7653
  | decide +kernel

theorem ok_root_3_2_4 : run_root_3_2 T5_4 suffix7653 = some suffix7658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_4 ([0, 2893143314086496866, 3017938884566248394, 3314656808813595186, 3108648671167023482] ++ tail) = some tail from by
      intro tail
      rfl) suffix7658
  | decide +kernel

theorem ok_root_3_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.l T4_2.l T5_5.l suffix7659 = some suffix7671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.l T4_2.l T5_5.l ([0, 9, 3433687861939902874, 2631679285792762926, 2060544404606159222, 3333787141677636614, 3226206053523618418, 2479102496747800986, 9, 3208333079696922818, 9, 2838694845444676562] ++ tail) = some tail from by
      intro tail
      rfl) suffix7671
  | decide +kernel

theorem ok_root_3_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.l T4_2.l T5_5.r suffix7671 = some suffix7692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.l T4_2.l T5_5.r ([0, 2290777019861776386, 1796185672004924642, 3110105730863068890, 9, 1543268043943762098, 639271342536914090, 2794783697440601874, 2300280310685758382, 2038532654264342162, 1229305402181546190, 3020017249533555890, 2570585103633739910, 1686644720982539090, 791246414607456746, 2514954341115026074, 5, 9, 1453126429976147930, 2650150840621848842, 2281620793840367114] ++ tail) = some tail from by
      intro tail
      rfl) suffix7692
  | decide +kernel

theorem ok_root_3_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.l T4_2.r T5_5.l suffix7692 = some suffix7693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.l T4_2.r T5_5.l ([3662896827574761746] ++ tail) = some tail from by
      intro tail
      rfl) suffix7693
  | decide +kernel

theorem ok_root_3_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.l T4_2.r T5_5.r suffix7693 = some suffix7698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.l T4_2.r T5_5.r ([0, 3600557727874545250, 5, 3672695208014771282, 3371754332050419902] ++ tail) = some tail from by
      intro tail
      rfl) suffix7698
  | decide +kernel

theorem ok_root_3_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.r T4_2.l T5_5.l suffix7698 = some suffix7699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.r T4_2.l T5_5.l ([2758607423499216714] ++ tail) = some tail from by
      intro tail
      rfl) suffix7699
  | decide +kernel

theorem ok_root_3_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.r T4_2.l T5_5.r suffix7699 = some suffix7700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.r T4_2.l T5_5.r ([2417090496208196302] ++ tail) = some tail from by
      intro tail
      rfl) suffix7700
  | decide +kernel

theorem ok_root_3_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.r T4_2.r T5_5.l suffix7700 = some suffix7700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7700
  | decide +kernel

theorem ok_root_3_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.r T4_2.r T5_5.r suffix7700 = some suffix7701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.r T4_2.r T5_5.r ([3074334077537398790] ++ tail) = some tail from by
      intro tail
      rfl) suffix7701
  | decide +kernel

theorem ok_root_3_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.l T4_2.l T5_5.l suffix7701 = some suffix7701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7701
  | decide +kernel

theorem ok_root_3_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_3.l T4_2.l T5_5.r suffix7701 = some suffix7702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_3.l T4_2.l T5_5.r ([1768087711915563338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7702
  | decide +kernel

theorem ok_root_3_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.l T4_2.r T5_5.l suffix7702 = some suffix7702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7702
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_10
