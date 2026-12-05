import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_6_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_10.l suffix2607 = some suffix2613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_10.l ([0, 5835176388831770, 21, 5179562591849466, 6459452767971738, 7752073368710238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2613
  | decide +kernel

theorem ok_root_7_6_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_10.r suffix2613 = some suffix2736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_10.r ([0, 1015229693521304726, 799856496878857854, 6916352481889374, 0, 587, 587, 587, 587, 587, 21, 520509818198838090, 587, 587, 7354937186978982, 21, 603321401315930110, 0, 987, 987, 587, 987, 987, 987, 987, 987, 987, 0, 587, 4492622377120701002, 587, 587, 987, 987, 987, 987, 987, 587, 587, 2650641067338939846, 1354920904279257086, 2472023958120447998, 0, 987, 587, 987, 587, 587, 587, 587, 987, 587, 587, 987, 987, 587, 987, 987, 987, 587, 987, 987, 587, 987, 987, 587, 587, 987, 0, 587, 587, 987, 668988057391443390, 587, 587, 987, 2922559344359178238, 587, 587, 987, 1326688399567039750, 587, 587, 587, 587, 587, 587, 987, 987, 587, 587, 987, 987, 587, 587, 987, 987, 587, 587, 587, 587, 6669760413289266, 7415500466466726, 0, 587, 987, 587, 587, 587, 987, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 648110462832889854] ++ tail) = some tail from by
      intro tail
      rfl) suffix2736
  | decide +kernel

theorem ok_root_7_6_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_10.l suffix2736 = some suffix2737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_10.l ([136453789253297350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2737
  | decide +kernel

theorem ok_root_7_6_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_10.r suffix2737 = some suffix2954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_10.r ([0, 1757150963965706246, 2424008708907540486, 1157899629399777422, 2009413643571494974, 843184680544690326, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 5471057787015758, 0, 247, 247, 21, 247, 587, 247, 587, 587, 247, 247, 247, 247, 247, 247, 587, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1, 1424139506447851526, 1253447300842881030, 21, 50749024070963206, 1882943873146912774, 2558861559550238726, 1360244841613623518, 2198300803396575382, 0, 587, 247, 587, 247, 587, 587, 587, 587, 644454507844603910, 247, 419248181104849014, 247, 587, 587, 587, 247, 587, 587, 587, 587, 587, 587, 587, 587, 635333002330320902, 1207395356027219974, 455189017185243278, 247, 587, 587, 587, 587, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 587, 587, 987, 987, 587, 587, 587, 587, 21, 247, 21, 21, 587, 587, 587, 987, 587, 987, 987, 587, 587, 587, 587, 987, 987, 987, 987, 587, 587, 987, 587, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1342802377659367430, 2072710491614560262, 527228950829010950, 1540960392148058118, 365948255033602438, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 5783060632384470, 68503972104015902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2954
  | decide +kernel

theorem ok_root_7_6_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_10.l suffix2954 = some suffix2955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_10.l ([5967052865726450] ++ tail) = some tail from by
      intro tail
      rfl) suffix2955
  | decide +kernel

theorem ok_root_7_6_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_10.r suffix2955 = some suffix3004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_10.r ([0, 599435485851537990, 1523024578873049614, 21, 7404184208770678, 21, 21, 878324265184883358, 1774953307323507318, 1333626614292923426, 5496698339374450, 0, 987, 247, 21, 1023, 587, 247, 987, 1023, 21, 247, 21, 21, 21, 247, 21, 987, 247, 987, 1023, 587, 247, 987, 987, 987, 247, 21, 1360314703551934822, 987, 247, 987, 4819708993794558, 21, 5565989675972234, 887744837862043934, 21, 5835304945947714, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3004
  | decide +kernel

theorem ok_root_7_6_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_10.l suffix3004 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_10.l ([0, 21, 21, 6671275773687642, 6706065101051978, 7735077814201074, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

theorem ok_root_7_6_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_10.r suffix3011 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_10.r ([0, 6724482339759498, 0, 587, 247, 247, 247, 587, 587, 247, 247, 6794146650736514, 0, 587, 247, 587, 247, 587, 587, 587, 587, 247, 247, 587, 247, 587, 90001026808294670, 21, 8425248984616214, 114934147690652550, 6882159204542034, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 0, 247, 247, 247, 247, 587, 587, 587, 247, 247, 247, 247, 247, 587, 247, 587, 247, 587, 247, 247, 247, 587, 587, 587, 247, 247, 247, 247, 247, 587, 247, 587, 247, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 0, 247, 247, 587, 247, 587, 247, 587, 587, 247, 247, 247, 247, 587, 247, 587, 247, 247, 247, 587, 247, 587, 247, 587, 247, 247, 247, 247, 247, 587, 247, 587, 247, 8179391677295670, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 7950268518509606, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 6768127336560234, 0, 247, 247, 247, 247, 247, 247, 247, 587, 247, 587, 247, 247, 247, 247, 6794060416194490, 0, 247, 247, 247, 247, 587, 247, 247, 247, 247, 247, 247, 247, 247, 247, 587, 247, 247, 247, 247, 247, 587, 247, 247, 8214739258157922, 21, 7932753700629402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_7_6_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_10.l suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_10.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_7_6_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_10.r suffix3252 = some suffix3326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_10.r ([0, 21, 7962941464107182, 21, 21, 21, 0, 587, 587, 987, 587, 987, 587, 587, 987, 587, 0, 587, 587, 987, 7456526697962118, 587, 587, 587, 587, 587, 247, 21, 587, 587, 587, 247, 987, 587, 587, 587, 587, 587, 587, 247, 987, 987, 587, 247, 587, 587, 21, 6946387126021214, 21, 0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 21, 21, 0, 247, 587, 247, 247, 247, 247, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3326
  | decide +kernel

theorem ok_root_7_6_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_10.v) T1_8 T2_0 T3_7 T4_6 T5_10 suffix1094 = some suffix3326 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_0 T3_7 T4_6 T5_10 suffix1095 = some suffix3326
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_7_6_10_b0
            · exact ok_root_7_6_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
            · exact ok_root_7_6_10_b2
            · exact ok_root_7_6_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_7_6_10_b4
            · exact ok_root_7_6_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_7_6_10_b6
            · exact ok_root_7_6_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_7_6_10_b8
            · exact ok_root_7_6_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
            · exact ok_root_7_6_10_b10
            · exact ok_root_7_6_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
            · exact ok_root_7_6_10_b12
            · exact ok_root_7_6_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_7_6_10_b14
            · exact ok_root_7_6_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_7_6_10_b16
            · exact ok_root_7_6_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
            · exact ok_root_7_6_10_b18
            · exact ok_root_7_6_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_7_6_10_b20
            · exact ok_root_7_6_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2613)
            · exact ok_root_7_6_10_b22
            · exact ok_root_7_6_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_7_6_10_b24
            · exact ok_root_7_6_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
            · exact ok_root_7_6_10_b26
            · exact ok_root_7_6_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_7_6_10_b28
            · exact ok_root_7_6_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_7_6_10_b30
            · exact ok_root_7_6_10_b31

theorem ok_root_7_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_11.l suffix3327 = some suffix3328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3328
  | decide +kernel

theorem ok_root_7_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_11.r suffix3328 = some suffix3328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3328
  | decide +kernel

theorem ok_root_7_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_11.l suffix3328 = some suffix3329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3329
  | decide +kernel

theorem ok_root_7_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_11.r suffix3329 = some suffix3329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3329
  | decide +kernel

theorem ok_root_7_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_11.l suffix3329 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_7_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_11.r suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_7_6_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_11.l suffix3330 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_11.l ([1489694150721805130] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_7_6_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_11.r suffix3331 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_7_6_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_11.l suffix3331 = some suffix3332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3332
  | decide +kernel

theorem ok_root_7_6_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_11.r suffix3332 = some suffix3332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3332
  | decide +kernel

theorem ok_root_7_6_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_11.l suffix3332 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_11.l ([602925468900492158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_7_6_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_11.r suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_7_6_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_11.l suffix3333 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_11.l ([755759805641003606] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_7_6_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_11.r suffix3334 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_7_6_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_11.l suffix3334 = some suffix3335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_11.l ([7856838802196618] ++ tail) = some tail from by
      intro tail
      rfl) suffix3335
  | decide +kernel

theorem ok_root_7_6_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_11.r suffix3335 = some suffix3335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3335
  | decide +kernel

theorem ok_root_7_6_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_11.l suffix3335 = some suffix3432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_11.l ([0, 4095067238729331230, 9, 4302848307253744786, 4320879576679978498, 3644628600781889566, 3396947758196187630, 2251507296225989090, 0, 9, 9, 587, 587, 247, 247, 247, 247, 247, 247, 247, 247, 4166917952782746238, 3995807057005683746, 4608872887665882274, 4536832108617987706, 3761524107201970310, 4257354923061108934, 3536352458070155870, 4095268724235551430, 0, 247, 967, 247, 247, 587, 967, 247, 587, 247, 247, 247, 247, 247, 247, 247, 247, 967, 967, 247, 967, 587, 967, 587, 967, 247, 247, 247, 247, 247, 247, 247, 247, 4609303835960382254, 0, 247, 4554521382398825382, 9, 9, 587, 4609179998950438442, 587, 4609197376413308586, 247, 247, 247, 247, 247, 247, 247, 247, 4139851962236797766, 4554459766798062542, 4094824607437325270, 4527446797623170138, 587, 4609127170852779586, 587, 4609144548315649730, 247, 247, 247, 247, 247, 247, 247, 247, 4609373272931628306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3432
  | decide +kernel

theorem ok_root_7_6_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_11.r suffix3432 = some suffix3432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3432
  | decide +kernel

theorem ok_root_7_6_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_11.l suffix3432 = some suffix3480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_11.l ([0, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 4203644239605184586, 3288697969403814946, 9, 9, 0, 9, 9, 9, 4608757529332741634, 9, 9, 1023, 9, 1023, 9, 1023, 4608942161336604050, 1023, 9, 9, 9, 9, 4608687100425565746, 4609153138283829050, 4518606131430160050, 9, 1023, 9, 1023, 9, 1023, 247, 1023, 4608871457635440218, 4096076645961365362, 2902042409004877922, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3480
  | decide +kernel

theorem ok_root_7_6_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_11.r suffix3480 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_11.r ([2966253680893462754] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_7_6_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_11.l suffix3481 = some suffix3560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_11.l ([0, 5, 5, 0, 587, 247, 0, 587, 587, 247, 587, 587, 587, 3871346814498117906, 3880485272374221474, 5, 0, 587, 587, 587, 587, 247, 247, 247, 247, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 247, 247, 247, 247, 587, 587, 587, 587, 3979723399248222274, 0, 587, 587, 587, 587, 587, 587, 247, 247, 247, 247, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 247, 247, 247, 247, 587, 247, 587, 587, 3997956854083754514, 3012413002063289630, 2733681684594597814, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3560
  | decide +kernel

theorem ok_root_7_6_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_11.r suffix3560 = some suffix3560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3560
  | decide +kernel

theorem ok_root_7_6_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_11.l suffix3560 = some suffix3597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_11.l ([0, 3610436008434211722, 729166553572067834, 2020937563733322966, 3835606738392931414, 0, 587, 4601095555462994562, 4294718813762714322, 587, 587, 4511067517678066250, 660675676471098170, 4195762767145597578, 587, 587, 587, 587, 4565013956107819650, 4258610851873151690, 4357813188843362970, 587, 587, 3674290789011455598, 587, 587, 813419544039066770, 4168679596688390794, 587, 587, 587, 3620300369965743702, 3646701844405132138, 736884438004903594, 3137601572424518522, 2301194906389626878, 1931758621772943358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3597
  | decide +kernel

theorem ok_root_7_6_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_11.r suffix3597 = some suffix3598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_11.r ([2939746654289263386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3598
  | decide +kernel

theorem ok_root_7_6_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_11.l suffix3598 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_11.l ([0, 2982758102666698758, 2802411601668349982, 0, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1841969369673675278, 2217102340218306566, 2226514481505181702, 490890580715048990, 3135678085435695110, 3626913045770002438, 2973341516113739910, 3635805397926486190, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 2994803200525766662, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1, 2361010742857531398, 3027890375019839494, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_7_6_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_11.r suffix3771 = some suffix3772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_11.r ([3048933738693939242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3772
  | decide +kernel

theorem ok_root_7_6_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_11.l suffix3772 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_11.l ([0, 9, 0, 247, 247, 247, 9, 247, 247, 1391160454294889534, 1163742180786357754, 8587026787971734, 21, 2631093868856402558, 3388168389777048254, 9, 0, 247, 247, 1023, 9, 247, 247, 1023, 9, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 1023, 9, 247, 247, 1023, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 9, 247, 247, 247, 247, 247, 247, 247, 0, 9, 9, 21, 9, 9, 9, 1023, 1023, 9, 9, 1023, 1023, 2920584366677428066, 1901467401592791270, 2793605956639219934, 1406115002140635886, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 6018705074443522, 1785493255852074266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_7_6_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_11.r suffix3891 = some suffix3892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3892
  | decide +kernel

theorem ok_root_7_6_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_11.l suffix3892 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_11.l ([0, 0, 247, 0, 247, 247, 247, 247, 587, 247, 247, 0, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 587, 587, 587, 587, 587, 587, 247, 247, 0, 587, 587, 247, 247, 587, 247, 587, 247, 587, 587, 247, 247, 247, 247, 587, 587, 587, 2814746465069678190, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 3520828546362986502, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 1008470896770902954, 0, 247, 247, 247, 247, 587, 247, 247, 247, 0, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_7_6_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_11.r suffix4075 = some suffix4076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4076
  | decide +kernel

theorem ok_root_7_6_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_11.l suffix4076 = some suffix4205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_11.l ([0, 0, 587, 196619952086469138, 247, 2850132058817714770, 7794376527244194, 85566287364228414, 0, 247, 247, 1097462146479475682, 656888868230789318, 587, 247, 587, 297234229392472694, 247, 247, 247, 247, 247, 247, 587, 247, 247, 247, 1023, 247, 247, 247, 587, 587, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 3647277987306872302, 247, 247, 247, 247, 247, 247, 8096853701234254, 760726114997754326, 0, 587, 587, 587, 587, 587, 587, 587, 247, 247, 587, 247, 587, 2364385849657573254, 531227785337892862, 1958903115714785198, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 7988552371579046, 683689531474045818, 0, 247, 247, 247, 247, 247, 247, 247, 0, 247, 247, 21, 549435345773776862] ++ tail) = some tail from by
      intro tail
      rfl) suffix4205
  | decide +kernel

theorem ok_root_7_6_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_11.r suffix4205 = some suffix4207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_11.r ([0, 3309252929932806274] ++ tail) = some tail from by
      intro tail
      rfl) suffix4207
  | decide +kernel

theorem ok_root_7_6_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_11.v) T1_8 T2_0 T3_7 T4_6 T5_11 suffix3326 = some suffix4207 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_0 T3_7 T4_6 T5_11 suffix3327 = some suffix4207
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
            · exact ok_root_7_6_11_b0
            · exact ok_root_7_6_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3329)
            · exact ok_root_7_6_11_b2
            · exact ok_root_7_6_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3330)
            · exact ok_root_7_6_11_b4
            · exact ok_root_7_6_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
            · exact ok_root_7_6_11_b6
            · exact ok_root_7_6_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
            · exact ok_root_7_6_11_b8
            · exact ok_root_7_6_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
            · exact ok_root_7_6_11_b10
            · exact ok_root_7_6_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
            · exact ok_root_7_6_11_b12
            · exact ok_root_7_6_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
            · exact ok_root_7_6_11_b14
            · exact ok_root_7_6_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_7_6_11_b16
            · exact ok_root_7_6_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_7_6_11_b18
            · exact ok_root_7_6_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_7_6_11_b20
            · exact ok_root_7_6_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
            · exact ok_root_7_6_11_b22
            · exact ok_root_7_6_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
            · exact ok_root_7_6_11_b24
            · exact ok_root_7_6_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_7_6_11_b26
            · exact ok_root_7_6_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4075)
            · exact ok_root_7_6_11_b28
            · exact ok_root_7_6_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4205)
            · exact ok_root_7_6_11_b30
            · exact ok_root_7_6_11_b31

theorem ok_root_7_6 : run_root_7 T4_6 suffix1085 = some suffix4207 := by
  have h12 : allH [] run_root_7_6 suffix4207 = some suffix4207 := rfl
  have h11 := prepend (f := run_root_7_6) ok_root_7_6_11 h12
  have h10 := prepend (f := run_root_7_6) ok_root_7_6_10 h11
  have h9 := prepend (f := run_root_7_6) ok_root_7_6_9 h10
  have h8 := prepend (f := run_root_7_6) ok_root_7_6_8 h9
  have h7 := prepend (f := run_root_7_6) ok_root_7_6_7 h8
  have h6 := prepend (f := run_root_7_6) ok_root_7_6_6 h7
  have h5 := prepend (f := run_root_7_6) ok_root_7_6_5 h6
  have h4 := prepend (f := run_root_7_6) ok_root_7_6_4 h5
  have h3 := prepend (f := run_root_7_6) ok_root_7_6_3 h4
  have h2 := prepend (f := run_root_7_6) ok_root_7_6_2 h3
  have h1 := prepend (f := run_root_7_6) ok_root_7_6_1 h2
  have h0 := prepend (f := run_root_7_6) ok_root_7_6_0 h1
  exact h0

theorem ok_root_7_7 : run_root_7 T4_7 suffix4207 = some suffix4228 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0, 3699825836994568790, 2902353463430531234, 2577131650649975506, 896550574532062318, 0, 0, 6502155265616362, 510315356840471306, 7011760903204070, 6625402708445554, 7161998108994186, 0, 9, 7442044116011218, 1884985150314654314, 1534293717255375926, 547741516604479970, 2110587343582275906, 7929874156014638, 1858667239199623802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4228
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix4228 = some suffix4231 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([1182978029338798850, 2200731547986827738, 7257557947624258] ++ tail) = some tail from by
      intro tail
      rfl) suffix4231
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix4231 = some suffix4234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([7276829807811458, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4234
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix4234 = some suffix4237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([7057953383766802, 421582641347697742, 1633147203566443514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4237
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix4237 = some suffix4238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([1182497712738671618] ++ tail) = some tail from by
      intro tail
      rfl) suffix4238
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix353 = some suffix4238 := by
  have h12 : allH [] run_root_7 suffix4238 = some suffix4238 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix4238 = some suffix4277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1560308151948450838, 2191374568172559798, 2713044937264384946, 2767465995408276894, 0, 0, 0, 1651932086623551094, 2525436269798890542, 0, 2812396292537412654, 1442924289867148838, 0, 7357249867132454, 0, 260416395958616062, 1661263895857209086, 7585137229016446, 503890812859162622, 7752442752339014, 8715742821895846, 7940923453639838, 0, 2597607354660822118, 1931891443920543742, 1481682559691136534, 333263512880697182, 2515299025123404578, 880290995828649254, 6758773383129914, 0, 0, 0, 0, 385712500043160590, 1435059570564144230, 1750293647233916142, 367399609376562326, 1461967162229923150] ++ tail) = some tail from by
      intro tail
      rfl) suffix4277
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4277 = some suffix4303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1804188599957659094, 0, 2569447928386554746, 0, 0, 0, 0, 3452611300310390210, 3592310968501778306, 3020002195920771618, 0, 7233882018479966, 0, 0, 3164530096761477194, 2705030787694074186, 3263732363901434314, 2957435105074748258, 0, 2236771058390670398, 845255831560658510, 2093161107803716910, 927019922171633142, 1246093309546339990, 313664276080827950, 7287079114104782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4303
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_0.v).add T3_10.v).add v.v) T1_8 T2_0 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix4303 = some suffix4303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4303
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix4303 = some suffix4303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4303
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix4303 = some suffix4303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4303
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix4303 = some suffix4303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4303
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix4303 = some suffix4304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4304
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix4304 = some suffix4412 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0, 2768974251630018566, 2786873853109289870, 1247495147260711286, 0, 0, 1914028772796260750, 801639690983170918, 0, 0, 21, 21, 1291103724272783534, 0, 3656166128487572182, 3444294936743801854, 2004030533737005062, 603481538829889910, 2022114884177281758, 927740114865423562, 3453024981524767598, 3390206910112769218, 3272986025560155586, 2246969521672765982, 1143587655917212582, 2228893121015178426, 1355273872243521130, 0, 2867372390210795042, 93172612680112298, 2957479420212737922, 7897346243008338, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 20195826770615246, 7655488913052706, 0, 504313042343817854, 8213190315701730, 576458176228848818, 8432740252571450, 170658663105558154, 21, 864504109087060878, 206380223598425722, 855681198070887826, 0, 727, 727, 727, 727, 727, 727, 727, 727, 1027, 727, 1027, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 449714971807315370, 7957519678797762, 440848140539524882, 8124301723031746, 324045473457370778, 0, 21, 7592842578622626, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 21, 21, 21, 0, 6986831399365506] ++ tail) = some tail from by
      intro tail
      rfl) suffix4412
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix4412 = some suffix4615 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 2616590400161473834, 864688587129308722, 2552624425524684866, 1175436504981764258, 0, 0, 2013107573621900338, 1143912820113516042, 1454660876456691698, 8654214742817698, 1472675412504525786, 612488047493438710, 0, 576458030438626778, 8582170897004506, 8916061436410138, 0, 21, 21, 8995295134641166, 8362371993398162, 0, 3466996922455221538, 3390471299708491298, 3255424445451884522, 2058143260205352290, 1175437604668688210, 2139154959095318346, 1418631640898685194, 9, 3110948368454829946, 3002949616205621426, 2228875176641660602, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 1152918850761160178, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 2255878924521662498, 1643556277628586442, 1526454312131139354, 0, 2966869284325693442, 8175587504991078, 21, 369292747727137626, 2831633090278799682, 2092893707434343638, 2750756970604493418, 0, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 7049580115267286, 504400297833028750, 8239011033292134, 432343219191756994, 702558947717200346, 1805431086753041494, 549437032940285694, 0, 729580194091374274, 8687431611873450, 900716696387893322, 8994886623418882, 170807805727471586, 8176979639327026, 17, 8361345304844810, 972774418956400514, 0, 727, 727, 727, 727, 727, 727, 1027, 727, 1027, 727, 1027, 1027, 1027, 1027, 1027, 1027, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 1027, 727, 1116889327808854266, 234183431762664130, 449995686323157098, 35303881168648634, 477166439602583954, 80497863418706594, 315240231953496050, 495392755392772386, 80568919139547306, 107722148969183642, 0, 7975077479438794, 8229854788418226, 21, 21, 21, 0, 727, 727, 727, 727, 727, 727, 727, 1027, 1027, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 21, 8317519039044482, 7794375328840610, 7811907519781474, 7983122003852042, 21, 8432473612343626, 21, 8652075126618674, 21, 21, 21, 0, 369291523972840146, 8589708590176978, 558442476042066810, 134734246458686306, 157597022924414974, 8635976715832242, 7922858897611426, 8230412714318794, 0, 7611190450834614, 8486238035824174, 21, 7865358294543314, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4615
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix4615 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0, 8907011679489534, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix4618 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix4618 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_00
