import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_02.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_10_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_6.l suffix12955 = some suffix12956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_6.l ([2948353632523065914] ++ tail) = some tail from by
      intro tail
      rfl) suffix12956
  | decide +kernel

theorem ok_root_9_10_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_6.r suffix12956 = some suffix13043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_10.l T5_6.r ([0, 2138334860849887282, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 765381069272061138, 19, 19, 19, 19, 19, 19, 19, 1670137185967789842, 19, 19, 19, 1625444490725614302, 19, 2579907285662868230, 19, 1697528202459653006, 19, 1570412413025524090, 1123922267672607754, 2246245089008278138, 1984732844925242686, 1327032971177237950, 1859560413546677434, 1337107302889973754, 557704806211565898, 1705989055366818306, 683963302681811874, 2984224099172812738, 0, 3254448872409793890, 19, 403, 19, 13, 19, 2867464760505116258, 19, 3056774274244649790, 19, 2589099203323814294, 19, 13, 19, 2651894511082275638, 2741469523954623938, 13, 3591550340789282666, 403, 403, 13, 13, 13, 3442940349396781210, 13, 13, 3092785479203259198, 3227400886458754386, 13, 13, 13, 2515868035265763578, 2380135240372182230, 13, 2839801047216458442, 2461533863873568270, 2615069667024291714, 1930786776793794618, 13, 2119928795330824770] ++ tail) = some tail from by
      intro tail
      rfl) suffix13043
  | decide +kernel

theorem ok_root_9_10_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_6.l suffix13043 = some suffix13043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13043
  | decide +kernel

theorem ok_root_9_10_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_6.r suffix13043 = some suffix13044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_9.r T4_10.r T5_6.r ([1614594715762564678] ++ tail) = some tail from by
      intro tail
      rfl) suffix13044
  | decide +kernel

theorem ok_root_9_10_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_10.v).add T5_6.v) T1_11 T2_2 T3_9 T4_10 T5_6 suffix11592 = some suffix13044 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_9 T4_10 T5_6 suffix11593 = some suffix13044
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11950)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11605)
            · exact ok_root_9_10_6_b0
            · exact ok_root_9_10_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
            · exact ok_root_9_10_6_b2
            · exact ok_root_9_10_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11878)
            · exact ok_root_9_10_6_b4
            · exact ok_root_9_10_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
            · exact ok_root_9_10_6_b6
            · exact ok_root_9_10_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11951)
            · exact ok_root_9_10_6_b8
            · exact ok_root_9_10_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
            · exact ok_root_9_10_6_b10
            · exact ok_root_9_10_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
            · exact ok_root_9_10_6_b12
            · exact ok_root_9_10_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
            · exact ok_root_9_10_6_b14
            · exact ok_root_9_10_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12132)
            · exact ok_root_9_10_6_b16
            · exact ok_root_9_10_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_9_10_6_b18
            · exact ok_root_9_10_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12544)
            · exact ok_root_9_10_6_b20
            · exact ok_root_9_10_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12639)
            · exact ok_root_9_10_6_b22
            · exact ok_root_9_10_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12645)
            · exact ok_root_9_10_6_b24
            · exact ok_root_9_10_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12952)
            · exact ok_root_9_10_6_b26
            · exact ok_root_9_10_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12956)
            · exact ok_root_9_10_6_b28
            · exact ok_root_9_10_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13043)
            · exact ok_root_9_10_6_b30
            · exact ok_root_9_10_6_b31

theorem ok_root_9_10_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_7.l suffix13045 = some suffix13126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_7.l ([0, 1023508733949439998, 1114020161856061438, 6478148163051310, 258275003300696062, 114880863586164734, 438752870646845438, 1873874943881998334, 1432610588601425918, 1892478255505862654, 1478191590505259006, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 564414500209434358, 19, 19, 19, 19, 19, 19, 19, 1468806407537496062, 19, 19, 19, 19, 19, 19, 19, 815, 19, 19, 19, 19, 1162719575945498622, 302858276935614462, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1271276132869361662, 582577891922247678, 834445072871329790] ++ tail) = some tail from by
      intro tail
      rfl) suffix13126
  | decide +kernel

theorem ok_root_9_10_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_7.r suffix13126 = some suffix13127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_10.l T5_7.r ([618012453206700030] ++ tail) = some tail from by
      intro tail
      rfl) suffix13127
  | decide +kernel

theorem ok_root_9_10_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_7.l suffix13127 = some suffix13128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_7.l ([429111916641107966] ++ tail) = some tail from by
      intro tail
      rfl) suffix13128
  | decide +kernel

theorem ok_root_9_10_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_7.r suffix13128 = some suffix13128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.l T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13128
  | decide +kernel

theorem ok_root_9_10_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_7.l suffix13128 = some suffix13164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_7.l ([0, 367345878866452478, 1901964455333449726, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1343746765389164542, 790147656965128190, 1, 1353430671679311870, 1, 943568729181200382] ++ tail) = some tail from by
      intro tail
      rfl) suffix13164
  | decide +kernel

theorem ok_root_9_10_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_7.r suffix13164 = some suffix13165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_10.l T5_7.r ([844277897481900030] ++ tail) = some tail from by
      intro tail
      rfl) suffix13165
  | decide +kernel

theorem ok_root_9_10_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_7.l suffix13165 = some suffix13166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_7.l ([1015520427176370078] ++ tail) = some tail from by
      intro tail
      rfl) suffix13166
  | decide +kernel

theorem ok_root_9_10_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_7.r suffix13166 = some suffix13166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.l T3_9.r T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13166
  | decide +kernel

theorem ok_root_9_10_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_7.l suffix13166 = some suffix13319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_7.l ([0, 7225155148663730, 21, 7392091945643206, 7013962454928934, 21, 21, 0, 19, 19, 815, 815, 19, 19, 19, 19, 815, 815, 19, 19, 19, 19, 19, 815, 815, 19, 19, 19, 19, 815, 815, 815, 815, 19, 19, 19, 19, 0, 815, 19, 815, 815, 19, 19, 815, 19, 815, 815, 6759151699983430, 21, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 0, 19, 19, 19, 19, 19, 19, 21, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 19, 19, 19, 19, 6987635411729814, 6503952729378606, 0, 815, 815, 815, 815, 815, 815, 815, 21, 21, 0, 19, 19, 19, 19, 19, 21, 19, 19, 19, 19, 19, 19, 19, 19, 815, 815, 8864799115842794, 21, 21, 0, 19, 19, 21, 815, 19, 19, 19, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix13319
  | decide +kernel

theorem ok_root_9_10_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_7.r suffix13319 = some suffix13320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_10.l T5_7.r ([6845913614404926] ++ tail) = some tail from by
      intro tail
      rfl) suffix13320
  | decide +kernel

theorem ok_root_9_10_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_7.l suffix13320 = some suffix13321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_7.l ([6881244987436262] ++ tail) = some tail from by
      intro tail
      rfl) suffix13321
  | decide +kernel

theorem ok_root_9_10_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_7.r suffix13321 = some suffix13321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.l T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13321
  | decide +kernel

theorem ok_root_9_10_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_7.l suffix13321 = some suffix13418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_7.l ([0, 7567794754149846, 7207283210923766, 7734645593210598, 7822589696347034, 21, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 7242468739481326, 60819560861646846, 547998470222323710, 736639841266610174, 88535616827965438, 295252667008851966, 0, 19, 19, 19, 19, 19, 19, 21, 19, 19, 19, 19, 19, 19, 19, 19, 8978959438763306, 19, 21, 21, 99077116943717770, 8336964148246818, 21, 7452672325799470, 7699462034832362, 21, 8203914374688254, 7672153710882686, 7857534027734310, 7470651402100278] ++ tail) = some tail from by
      intro tail
      rfl) suffix13418
  | decide +kernel

theorem ok_root_9_10_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_7.r suffix13418 = some suffix13423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_10.l T5_7.r ([0, 754030317938962430, 1, 7021946623545230, 151347880154583038] ++ tail) = some tail from by
      intro tail
      rfl) suffix13423
  | decide +kernel

theorem ok_root_9_10_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_7.l suffix13423 = some suffix13424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_7.l ([7241575672004406] ++ tail) = some tail from by
      intro tail
      rfl) suffix13424
  | decide +kernel

theorem ok_root_9_10_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_7.r suffix13424 = some suffix13425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.l T2_2.r T3_9.r T4_10.r T5_7.r ([7074526719954422] ++ tail) = some tail from by
      intro tail
      rfl) suffix13425
  | decide +kernel

theorem ok_root_9_10_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_7.l suffix13425 = some suffix13553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_7.l ([0, 2729188651415064174, 2287836442427526822, 2765445811786174462, 2711218095399292926, 2261060967772184574, 0, 19, 19, 403, 17, 19, 19, 19, 19, 19, 19, 403, 815, 19, 19, 19, 19, 403, 17, 403, 19, 19, 19, 17, 403, 815, 403, 815, 19, 19, 19, 19, 2215778319337959310, 1450167264376549366, 1684354195204624294, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 2225304032856199166, 1171338812896550910, 1711876813822111742, 17, 3404727556314918510, 2918339552833228398, 0, 403, 403, 403, 815, 403, 403, 403, 403, 403, 403, 403, 17, 2612094890176949518, 0, 19, 19, 403, 17, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 403, 403, 4165834848938860166, 3868597750131089062, 403, 17, 403, 4048741396057939430, 403, 403, 403, 4237892202366623342, 403, 3589374779656482582, 3152525770797723422, 1981590273320054246, 2612094666335530742] ++ tail) = some tail from by
      intro tail
      rfl) suffix13553
  | decide +kernel

theorem ok_root_9_10_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_7.r suffix13553 = some suffix13554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_10.l T5_7.r ([2269821120484494742] ++ tail) = some tail from by
      intro tail
      rfl) suffix13554
  | decide +kernel

theorem ok_root_9_10_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_7.l suffix13554 = some suffix13555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_7.l ([2017619757378022918] ++ tail) = some tail from by
      intro tail
      rfl) suffix13555
  | decide +kernel

theorem ok_root_9_10_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_7.r suffix13555 = some suffix13555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.l T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13555
  | decide +kernel

theorem ok_root_9_10_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_7.l suffix13555 = some suffix13640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_7.l ([0, 2703028297664081918, 2234637134999633918, 1, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 2216859354133467134, 1676691330225381374, 1748441794600038398, 2280713715866652670, 1, 1758218102808076286, 1, 3535586439450341374, 2981583118081961982, 3432654107966345214, 0, 19, 19, 19, 19, 19, 19, 3099001767818465278, 19, 19, 19, 19, 19, 19, 19, 19, 19, 4400021574203457326, 4030727031673192238, 3688453894174134238, 3499303044651757478, 4472281143365107526, 3742690320281227262, 3580455566904496126, 4175668091112610894, 19, 4165834436978200550, 3742496840498319302, 13, 4310353866969742958, 4211142734203645950, 3814721263942561790, 3170988207402119166, 2693800836295979006, 2621453314182328318, 3253041496636551062, 3099537105746268158, 2667398907798024190, 2595003050172706814] ++ tail) = some tail from by
      intro tail
      rfl) suffix13640
  | decide +kernel

theorem ok_root_9_10_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_7.r suffix13640 = some suffix13641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_10.l T5_7.r ([2135574186580774910] ++ tail) = some tail from by
      intro tail
      rfl) suffix13641
  | decide +kernel

theorem ok_root_9_10_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_7.l suffix13641 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_7.l ([2009649827151216638] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_7.r suffix13642 = some suffix13642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.l T3_9.r T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13642
  | decide +kernel

theorem ok_root_9_10_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.l suffix13643 = some suffix13676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.l ([0, 19, 19, 403, 815, 19, 19, 19, 19, 815, 815, 815, 815, 19, 19, 19, 19, 403, 815, 403, 815, 19, 19, 19, 19, 815, 815, 403, 815, 19, 19, 403, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13676
  | decide +kernel

theorem ok_root_9_10_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.r suffix13676 = some suffix13690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.r ([0, 815, 19, 19, 815, 19, 815, 815, 815, 19, 815, 815, 815, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13690
  | decide +kernel

theorem ok_root_9_10_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.l suffix13690 = some suffix13703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.l ([0, 815, 403, 815, 815, 815, 815, 403, 403, 815, 815, 403, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13703
  | decide +kernel

theorem ok_root_9_10_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.r suffix13703 = some suffix13704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.r ([482447403586899966] ++ tail) = some tail from by
      intro tail
      rfl) suffix13704
  | decide +kernel

theorem ok_root_9_10_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.l suffix13704 = some suffix13737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.l ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix13737
  | decide +kernel

theorem ok_root_9_10_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.r suffix13737 = some suffix13770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.r ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 815, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix13770
  | decide +kernel

theorem ok_root_9_10_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.l suffix13770 = some suffix13800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.l ([0, 19, 19, 249839826537454838, 19, 19, 240920571049680206, 19, 19, 19, 19, 19, 7348911173843730, 6874076325068054, 19, 19, 403, 681099055526895614, 19, 19, 483692618228702790, 735313628857065470, 403, 19, 7137822343486186, 69431958652132838, 19, 19, 160312788621728570, 6478303754034830] ++ tail) = some tail from by
      intro tail
      rfl) suffix13800
  | decide +kernel

theorem ok_root_9_10_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.r suffix13800 = some suffix13801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.r ([167101963541094398] ++ tail) = some tail from by
      intro tail
      rfl) suffix13801
  | decide +kernel

theorem ok_root_9_10_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.l suffix13801 = some suffix13825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.l ([0, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13825
  | decide +kernel

theorem ok_root_9_10_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.r suffix13825 = some suffix13833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.r ([0, 815, 815, 815, 815, 815, 815, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13833
  | decide +kernel

theorem ok_root_9_10_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.l suffix13833 = some suffix13834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.l ([150050600948983826] ++ tail) = some tail from by
      intro tail
      rfl) suffix13834
  | decide +kernel

theorem ok_root_9_10_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.r suffix13834 = some suffix13835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.r ([6494697562139710] ++ tail) = some tail from by
      intro tail
      rfl) suffix13835
  | decide +kernel

theorem ok_root_9_10_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.l suffix13835 = some suffix13868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.l ([0, 19, 19, 19, 19, 19, 19, 19, 19, 815, 815, 815, 815, 891709809707418262, 19, 8996706495173638, 815, 19, 19, 815, 19, 19, 19, 19, 19, 815, 815, 815, 815, 815, 815, 815, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13868
  | decide +kernel

theorem ok_root_9_10_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.r suffix13868 = some suffix13899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.r ([0, 19, 815, 19, 815, 19, 19, 19, 19, 815, 815, 815, 815, 21, 815, 21, 19, 815, 815, 815, 19, 19, 19, 19, 815, 815, 815, 815, 815, 815, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13899
  | decide +kernel

theorem ok_root_9_10_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.l suffix13899 = some suffix13913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.l ([0, 815, 815, 19, 19, 21, 815, 815, 8398924339762850, 19, 7950920168126498, 7322213707774698, 189043891767980982, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13913
  | decide +kernel

theorem ok_root_9_10_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.r suffix13913 = some suffix13914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.l T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.r ([6696604041522662] ++ tail) = some tail from by
      intro tail
      rfl) suffix13914
  | decide +kernel

theorem ok_root_9_10_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.l suffix13914 = some suffix13939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.l ([0, 403, 815, 403, 815, 403, 815, 403, 403, 403, 815, 403, 403, 815, 403, 815, 403, 403, 815, 403, 403, 403, 815, 403, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix13939
  | decide +kernel

theorem ok_root_9_10_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.r suffix13939 = some suffix13940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.l T5_7.l.r ([1301546454128466622] ++ tail) = some tail from by
      intro tail
      rfl) suffix13940
  | decide +kernel

theorem ok_root_9_10_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.l suffix13940 = some suffix13947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.l ([0, 403, 403, 403, 403, 815, 403] ++ tail) = some tail from by
      intro tail
      rfl) suffix13947
  | decide +kernel

theorem ok_root_9_10_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.r suffix13947 = some suffix13948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.l T4_10.l.r T5_7.l.r ([2035634077585075718] ++ tail) = some tail from by
      intro tail
      rfl) suffix13948
  | decide +kernel

theorem ok_root_9_10_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.l suffix13948 = some suffix13981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.l ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 403, 19, 19, 19, 19, 19, 403, 4481235566343126238, 403, 403, 403, 19, 403, 3976683467318566630, 403, 815, 403, 815, 3627508769030670098, 3843048231968946538, 403, 1540420527862254602] ++ tail) = some tail from by
      intro tail
      rfl) suffix13981
  | decide +kernel

theorem ok_root_9_10_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.r suffix13981 = some suffix14003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.l T5_7.l.r ([0, 19, 19, 19, 19, 19, 19, 19, 815, 815, 19, 19, 19, 19, 4084770004006288886, 17, 4264913611068628598, 3607388989091188510, 815, 815, 4112503346986269718, 3976683218076581638] ++ tail) = some tail from by
      intro tail
      rfl) suffix14003
  | decide +kernel

theorem ok_root_9_10_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.l suffix14003 = some suffix14032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.l ([0, 403, 403, 403, 1468691801435058174, 19, 19, 403, 1495933129751216126, 403, 815, 403, 383817371435270142, 403, 19, 403, 564220489078472702, 403, 403, 403, 403, 403, 2297071777326002174, 403, 403, 403, 1351485612295236542, 403, 1837985919233265662] ++ tail) = some tail from by
      intro tail
      rfl) suffix14032
  | decide +kernel

theorem ok_root_9_10_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.r suffix14032 = some suffix14033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.l T3_9.l.r T4_10.l.r T5_7.l.r ([1008812620660837882] ++ tail) = some tail from by
      intro tail
      rfl) suffix14033
  | decide +kernel

theorem ok_root_9_10_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.l suffix14033 = some suffix14040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.l ([0, 815, 815, 815, 815, 815, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix14040
  | decide +kernel

theorem ok_root_9_10_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.r suffix14040 = some suffix14041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.l T5_7.l.r ([887945145532545158] ++ tail) = some tail from by
      intro tail
      rfl) suffix14041
  | decide +kernel

theorem ok_root_9_10_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.l suffix14041 = some suffix14042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.l ([865761816556066598] ++ tail) = some tail from by
      intro tail
      rfl) suffix14042
  | decide +kernel

theorem ok_root_9_10_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.r suffix14042 = some suffix14043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.l T4_10.l.r T5_7.l.r ([139618377926274998] ++ tail) = some tail from by
      intro tail
      rfl) suffix14043
  | decide +kernel

theorem ok_root_9_10_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.l suffix14043 = some suffix14072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.l ([0, 815, 815, 815, 815, 19, 19, 815, 19, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 3416349760266585402, 815, 1600260709468977218, 815, 13, 815, 2966794640791495286, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix14072
  | decide +kernel

theorem ok_root_9_10_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.r suffix14072 = some suffix14092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.l T5_7.l.r ([0, 815, 815, 815, 19, 815, 19, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815] ++ tail) = some tail from by
      intro tail
      rfl) suffix14092
  | decide +kernel

theorem ok_root_9_10_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.l suffix14092 = some suffix14105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.l ([0, 815, 815, 1096060522767341882, 815, 9, 7137178392148874, 9, 815, 403, 815, 2534457873495139166, 2803209300760406354] ++ tail) = some tail from by
      intro tail
      rfl) suffix14105
  | decide +kernel

theorem ok_root_9_10_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.r suffix14105 = some suffix14106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_2.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_11.r.r T2_2.r.r T3_9.l.r T4_10.l.r T5_7.l.r ([942269622657331198] ++ tail) = some tail from by
      intro tail
      rfl) suffix14106
  | decide +kernel

theorem ok_root_9_10_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.l T4_10.l T5_7.l suffix13642 = some suffix14106 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_2.r T3_9.l T4_10.l T5_7.l suffix13643 = some suffix14106
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13914)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13801)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13676)
            · exact ok_root_9_10_7_b24_b0
            · exact ok_root_9_10_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13703)
            · exact ok_root_9_10_7_b24_b2
            · exact ok_root_9_10_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13737)
            · exact ok_root_9_10_7_b24_b4
            · exact ok_root_9_10_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13800)
            · exact ok_root_9_10_7_b24_b6
            · exact ok_root_9_10_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13825)
            · exact ok_root_9_10_7_b24_b8
            · exact ok_root_9_10_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13834)
            · exact ok_root_9_10_7_b24_b10
            · exact ok_root_9_10_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13868)
            · exact ok_root_9_10_7_b24_b12
            · exact ok_root_9_10_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13913)
            · exact ok_root_9_10_7_b24_b14
            · exact ok_root_9_10_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13939)
            · exact ok_root_9_10_7_b24_b16
            · exact ok_root_9_10_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13947)
            · exact ok_root_9_10_7_b24_b18
            · exact ok_root_9_10_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13981)
            · exact ok_root_9_10_7_b24_b20
            · exact ok_root_9_10_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14032)
            · exact ok_root_9_10_7_b24_b22
            · exact ok_root_9_10_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14040)
            · exact ok_root_9_10_7_b24_b24
            · exact ok_root_9_10_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14042)
            · exact ok_root_9_10_7_b24_b26
            · exact ok_root_9_10_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14072)
            · exact ok_root_9_10_7_b24_b28
            · exact ok_root_9_10_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14105)
            · exact ok_root_9_10_7_b24_b30
            · exact ok_root_9_10_7_b24_b31

theorem ok_root_9_10_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_10.l T5_7.r suffix14106 = some suffix14113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_10.l T5_7.r ([0, 1595178299677044734, 672656914419257342, 6098726701486078, 2702271214905237502, 2117470989413842942, 1324742008390520830] ++ tail) = some tail from by
      intro tail
      rfl) suffix14113
  | decide +kernel

theorem ok_root_9_10_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_7.l suffix14113 = some suffix14114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_7.l ([104354764368965630] ++ tail) = some tail from by
      intro tail
      rfl) suffix14114
  | decide +kernel

theorem ok_root_9_10_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_7.r suffix14114 = some suffix14115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_9.l T4_10.r T5_7.r ([131024775280734206] ++ tail) = some tail from by
      intro tail
      rfl) suffix14115
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
