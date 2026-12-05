import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_11.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_1.r suffix3378 = some suffix3499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_1.r ([0, 3521603523202978766, 3890617406648759426, 0, 419, 4457318980264178310, 379, 4376236594827547182, 419, 419, 419, 4187969296905556022, 419, 419, 379, 1075, 419, 419, 419, 419, 419, 4385234989483037334, 4142326491059220830, 13, 419, 4314096595009802318, 3863780312233336838, 4196967777460465670, 419, 4169743912606814542, 1075, 4061622337236725990, 419, 419, 419, 3665762502766288998, 3629294365077664550, 3165844956805292798, 3030798738204115310, 3282780509500203646, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 2796373745241359722, 0, 419, 419, 419, 1075, 419, 419, 419, 419, 419, 419, 419, 1075, 419, 419, 419, 419, 419, 419, 419, 1075, 419, 419, 419, 419, 419, 1075, 1075, 1075, 419, 419, 419, 419, 2652249967231190050, 2562388483916334098, 9, 2445339071638528702, 2706328046484366230, 3310119333857964822, 5, 2913582664500728246, 3354627564777100022, 3102979554979021358, 2913828499537576110, 3301085548446277958, 1238488824523381874, 2652619626509280402, 702341636185020758, 2463468639728599822, 2418431848978834278, 2715537710497014758, 2274316828448907798, 2616511432692195998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3499
  | decide +kernel

theorem ok_root_4_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_1.l suffix3499 = some suffix3500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_1.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3500
  | decide +kernel

theorem ok_root_4_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_1.r suffix3500 = some suffix3500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3500
  | decide +kernel

theorem ok_root_4_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_1.l suffix3500 = some suffix3501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3501
  | decide +kernel

theorem ok_root_4_5_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_1.r suffix3501 = some suffix3501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3501
  | decide +kernel

theorem ok_root_4_5_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_1.l suffix3501 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_1.l ([2490035738192647542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_4_5_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_1.r suffix3502 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_4_5_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_1.l suffix3502 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_1.l ([2035058815233167606] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_4_5_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_1.r suffix3503 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_1.r ([2607135211351184458] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_4_5_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_1.l suffix3504 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_1.l ([864408058233625242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_4_5_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_1.r suffix3505 = some suffix3506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_1.r ([1823068320362928554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3506
  | decide +kernel

theorem ok_root_4_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_1.l suffix3506 = some suffix3513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_1.l ([0, 8672095815522090, 2128992609018844954, 1489591962750817474, 21, 8601438504069194, 8161818520512106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3513
  | decide +kernel

theorem ok_root_4_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_1.r suffix3513 = some suffix3514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_1.r ([918303132511901802] ++ tail) = some tail from by
      intro tail
      rfl) suffix3514
  | decide +kernel

theorem ok_root_4_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_1.l suffix3514 = some suffix3521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_1.l ([0, 2121193622015902906, 5, 17, 17, 1706862593355408858, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3521
  | decide +kernel

theorem ok_root_4_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_1.r suffix3521 = some suffix3522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_1.r ([1941050757549660122] ++ tail) = some tail from by
      intro tail
      rfl) suffix3522
  | decide +kernel

theorem ok_root_4_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_1.l suffix3522 = some suffix3539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_1.l ([0, 927739537995154774, 2418432446816965278, 1265510590372503702, 2040130352971202726, 17, 2580561680922124694, 1931972712786812934, 2364389087812460558, 607983508699395982, 819653266178209986, 270214381335409390, 243193171365676634, 17, 17, 1283524297103520134, 1724877481164972430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3539
  | decide +kernel

theorem ok_root_4_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_1.r suffix3539 = some suffix3550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_1.r ([0, 5, 2724466664833487254, 5, 2796735003991859310, 1986086650351273010, 1715870896047800998, 2274317550245569238, 2301338409250882326, 2139208977326621126, 2499497187815891486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3550
  | decide +kernel

theorem ok_root_4_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_5.v).add T5_1.v) T1_3 T2_11 T3_4 T4_5 T5_1 suffix1318 = some suffix3550 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_11 T3_4 T4_5 T5_1 suffix1319 = some suffix3550
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_4_5_1_b0
            · exact ok_root_4_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1634)
            · exact ok_root_4_5_1_b2
            · exact ok_root_4_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
            · exact ok_root_4_5_1_b4
            · exact ok_root_4_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_4_5_1_b6
            · exact ok_root_4_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
            · exact ok_root_4_5_1_b8
            · exact ok_root_4_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_4_5_1_b10
            · exact ok_root_4_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_4_5_1_b12
            · exact ok_root_4_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
            · exact ok_root_4_5_1_b14
            · exact ok_root_4_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
            · exact ok_root_4_5_1_b16
            · exact ok_root_4_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3501)
            · exact ok_root_4_5_1_b18
            · exact ok_root_4_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
            · exact ok_root_4_5_1_b20
            · exact ok_root_4_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_4_5_1_b22
            · exact ok_root_4_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_4_5_1_b24
            · exact ok_root_4_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
            · exact ok_root_4_5_1_b26
            · exact ok_root_4_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3521)
            · exact ok_root_4_5_1_b28
            · exact ok_root_4_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
            · exact ok_root_4_5_1_b30
            · exact ok_root_4_5_1_b31

theorem ok_root_4_5_2 : run_root_4_5 T5_2 suffix3550 = some suffix3556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_2 ([0, 2588165903862471386, 2380983381312674442, 2516860786900494154, 1886145674236401874, 2040086646946494050] ++ tail) = some tail from by
      intro tail
      rfl) suffix3556
  | decide +kernel

theorem ok_root_4_5_3 : run_root_4_5 T5_3 suffix3556 = some suffix3557 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_3 ([2443048861939121318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3557
  | decide +kernel

theorem ok_root_4_5_4 : run_root_4_5 T5_4 suffix3557 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_4 ([2422945194507881750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_4_5_5 : run_root_4_5 T5_5 suffix3558 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_4_5_6 : run_root_4_5 T5_6 suffix3558 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_4_5_7 : run_root_4_5 T5_7 suffix3558 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_4_5_8 : run_root_4_5 T5_8 suffix3558 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_4_5_9 : run_root_4_5 T5_9 suffix3558 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_4_5_10 : run_root_4_5 T5_10 suffix3558 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_4_5_11 : run_root_4_5 T5_11 suffix3558 = some suffix3559 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3559
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix437 = some suffix3559 := by
  have h12 : allH [] run_root_4_5 suffix3559 = some suffix3559 := rfl
  have h11 := prepend (f := run_root_4_5) ok_root_4_5_11 h12
  have h10 := prepend (f := run_root_4_5) ok_root_4_5_10 h11
  have h9 := prepend (f := run_root_4_5) ok_root_4_5_9 h10
  have h8 := prepend (f := run_root_4_5) ok_root_4_5_8 h9
  have h7 := prepend (f := run_root_4_5) ok_root_4_5_7 h8
  have h6 := prepend (f := run_root_4_5) ok_root_4_5_6 h7
  have h5 := prepend (f := run_root_4_5) ok_root_4_5_5 h6
  have h4 := prepend (f := run_root_4_5) ok_root_4_5_4 h5
  have h3 := prepend (f := run_root_4_5) ok_root_4_5_3 h4
  have h2 := prepend (f := run_root_4_5) ok_root_4_5_2 h3
  have h1 := prepend (f := run_root_4_5) ok_root_4_5_1 h2
  have h0 := prepend (f := run_root_4_5) ok_root_4_5_0 h1
  exact h0

noncomputable def run_root_4_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_6.v).add v.v) T1_3 T2_11 T3_4 T4_6 v

theorem ok_root_4_6_0 : run_root_4_6 T5_0 suffix3559 = some suffix3625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_0 ([0, 0, 1605625624500699142, 4563802115107762, 6996663553143270, 0, 1, 1080132135982419974, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1579689196571844614, 1, 1552984275294101510, 0, 21, 0, 291, 291, 291, 291, 21, 21, 7592387907868506, 21, 291, 21, 21, 0, 0, 291, 291, 291, 291, 291, 291, 503749234156106946, 291, 621089570020127486, 990771552532296222, 291, 1328559597584888078, 291, 291, 540112643193566006, 1292530731896738158, 692866926182576134, 1670525967563747334, 1, 44620399698244406, 26412908124566062, 1044833138896531662, 441078703300612102, 1553362111779966982, 21, 539366826777694214, 8698509153833014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3625
  | decide +kernel

theorem ok_root_4_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_6.l T5_1.l suffix3626 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_6.l T5_1.l ([0, 2722245652843016934, 1423145307156548458, 2476987885963123522, 0, 291, 291, 291, 291, 291, 379, 379, 379, 291, 291, 291, 291, 291, 291, 1191, 379, 291, 291, 0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 1263096965913469390, 1407871860839424558, 2524535869756101590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_4_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_6.l T5_1.r suffix3663 = some suffix3665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_6.l T5_1.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3665
  | decide +kernel

theorem ok_root_4_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_6.r T5_1.l suffix3665 = some suffix3665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3665
  | decide +kernel

theorem ok_root_4_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_6.r T5_1.r suffix3665 = some suffix3665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3665
  | decide +kernel

theorem ok_root_4_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_6.l T5_1.l suffix3665 = some suffix3725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_6.l T5_1.l ([0, 2777638515202809862, 3408142995358109726, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 379, 291, 291, 379, 379, 291, 379, 291, 379, 3998176118829559934, 3620313056381501446, 379, 379, 379, 291, 3710446707319955462, 379, 2066060728936701958, 2615509091608338438, 2471859374753488902, 2850232472679981062, 1, 1, 2093416672674340870, 2705941895709097990, 1, 2724105295060951046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3725
  | decide +kernel

theorem ok_root_4_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_6.l T5_1.r suffix3725 = some suffix3728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_6.l T5_1.r ([0, 3462194986681659766, 3282675171576987654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3728
  | decide +kernel

theorem ok_root_4_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_6.r T5_1.l suffix3728 = some suffix3729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_6.r T5_1.l ([1957679591823343622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3729
  | decide +kernel

theorem ok_root_4_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_6.r T5_1.r suffix3729 = some suffix3729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3729
  | decide +kernel

theorem ok_root_4_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_6.l T5_1.l suffix3729 = some suffix3856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_6.l T5_1.l ([0, 4757221412170934, 1233994122731465838, 0, 379, 379, 379, 379, 291, 291, 291, 379, 379, 379, 379, 379, 379, 379, 379, 379, 1191, 379, 291, 379, 379, 379, 21, 379, 379, 1191, 379, 21, 379, 0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 6961487267779454, 1105655696472736614, 21, 5390427861978206, 5592952519461546, 0, 379, 379, 379, 379, 379, 379, 1075, 379, 21, 1075, 379, 0, 379, 379, 379, 379, 379, 379, 379, 379, 1075, 1075, 379, 379, 379, 379, 379, 379, 1075, 1075, 379, 379, 379, 379, 379, 379, 1075, 1075, 1075, 1075, 1075, 379, 7215607455290922, 7357121879659738, 7489149752566826, 0, 1191, 3637030530228507470, 1191, 2576762673056233738, 1191, 718750749316658802, 1300889266656051206, 2678397128020386182, 21, 21, 7335351615539126, 7603386848433298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3856
  | decide +kernel

theorem ok_root_4_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_6.l T5_1.r suffix3856 = some suffix3909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_6.l T5_1.r ([0, 2323865515736906730, 0, 379, 379, 379, 379, 379, 379, 1075, 379, 13, 13, 346785365364305350, 1684354918100040926, 4679159752321970, 0, 379, 1075, 379, 379, 1075, 379, 379, 1075, 1075, 1075, 1075, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1555659416598329866, 737029029276361686, 13, 2317563800633234618, 5659872483306362, 629553966776058986, 1822858334224762042, 449238457993691942] ++ tail) = some tail from by
      intro tail
      rfl) suffix3909
  | decide +kernel

theorem ok_root_4_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_6.r T5_1.l suffix3909 = some suffix3910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_6.r T5_1.l ([6864738658096458] ++ tail) = some tail from by
      intro tail
      rfl) suffix3910
  | decide +kernel

theorem ok_root_4_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_6.r T5_1.r suffix3910 = some suffix3911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_6.r T5_1.r ([394034178488509826] ++ tail) = some tail from by
      intro tail
      rfl) suffix3911
  | decide +kernel

theorem ok_root_4_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_6.l T5_1.l suffix3911 = some suffix4152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_6.l T5_1.l ([0, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 379, 379, 379, 291, 291, 291, 379, 291, 291, 291, 291, 291, 291, 291, 291, 900717761913450902, 379, 810645915420201190, 379, 291, 2112186593760460942, 1661826364979163254, 379, 0, 379, 379, 379, 379, 291, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 1318823684394332166, 0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 2048846297475973126, 2454240988813033478, 1994521661590642694, 2327849868357902342, 0, 621256558113715142, 379, 379, 379, 1355581100708753974, 379, 1319552415375757750, 379, 467896427373131074, 1075, 21, 379, 990789230344958766, 1346573927089558214, 954760553593500342, 1319552423831425614, 504154223332553646, 909724943841473118, 21, 379, 1265509151186522638, 1652819053920989606, 1220473258008850830, 1625797550662873382, 21, 1075, 21, 864688466632307478, 1247494761141113510, 21, 1211466067218182702, 0, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 1075, 379, 379, 379, 379, 379, 379, 379, 2040128948082295110, 379, 379, 379, 1075, 1075, 379, 379, 1075, 1075, 1580761519920370134, 379, 225002892342325302, 981625646624468998, 1499697104593219766, 1932043020646981854, 1463466203769368582, 1850837614596296710, 0, 1191, 1191, 2264878595655008262, 291, 2553346229843460102, 2490190273454800902, 1191, 1191, 1454626096005992454, 1652819131406545094, 2076157865528049758, 2040085139642351622, 1191, 2058143535796707358, 0, 1191, 3602246250647265286, 2868220594638110726, 13, 2940576937776529414, 3318800424996798470, 2859415344620093446, 3210634791910875142, 1191, 2922571738969284614, 2175008947372064774, 379, 2499487786393411590, 2895708084223696902, 2445321437098606598, 2814537694991007750, 2922518576082411526, 1191, 1191, 1191, 2868633735788519430, 1174761324592238598, 1760247211622891526, 1922684004221075462, 2301048275973029894, 1, 2192697925067882502, 90070653737824598, 0, 8065461432018286, 1075, 1382603591716696286, 2013107990242738238, 1995093012005208342, 2373395689757049030, 1959064283730948254, 2337366944302932046, 1075, 1075, 21, 1075, 1535725489345597982, 1075, 1499696778242806190, 1868992213790290270, 1191, 2058144003754827926, 1977079279215321094, 1959064283772788958, 2355381360034095246, 1923035555498532966, 2310345415325245462, 21, 21, 21, 1481682345423852014, 1850977806732730782, 21, 1814949078458470702, 8830235046653998, 756445734319173638, 1274517269480001630, 1733884757553340542, 1292259126746075142, 1679621724342050822] ++ tail) = some tail from by
      intro tail
      rfl) suffix4152
  | decide +kernel

theorem ok_root_4_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_6.l T5_1.r suffix4152 = some suffix4260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_6.l T5_1.r ([0, 0, 379, 379, 13, 379, 379, 379, 379, 379, 379, 379, 379, 379, 3719577068872376326, 379, 13, 379, 379, 3611692919017603078, 379, 3363467638021788150, 2579867562575618054, 2877685275899748358, 3192787819229208838, 2679227670883205126, 0, 379, 379, 379, 379, 379, 1075, 379, 379, 379, 1075, 379, 379, 1075, 1075, 379, 379, 379, 1075, 379, 379, 1075, 1075, 379, 379, 1075, 1075, 379, 1075, 1075, 1075, 379, 1075, 2490138187580564142, 1688743933584998406, 2328043991526064430, 2328316051934765390, 2625324971871937118, 2220238603075502086, 2535332281600893198, 2598207545417293934, 13, 2345768283046543366, 2706469342746148870, 3129931187701063686, 2535059706525949958, 0, 1075, 1075, 1075, 2742691138206171262, 3075957759588343886, 2706662384162119694, 13, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 2670625203433684998, 13, 2571405214164779014, 2733684016327868486, 3075957845571477518, 2679588044316876806, 1859985375278866854, 2337367266307612982, 1787927858575622430, 2193251635942826334, 2499496633799409966, 2166230089743442158, 2472475079018479806, 2256303220112277886, 1445540775204700166, 13, 2148216184978784462, 2508504352501653814, 2049013891008741382, 2400418030248370182] ++ tail) = some tail from by
      intro tail
      rfl) suffix4260
  | decide +kernel

theorem ok_root_4_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_6.r T5_1.l suffix4260 = some suffix4261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_6.r T5_1.l ([926808636178829318] ++ tail) = some tail from by
      intro tail
      rfl) suffix4261
  | decide +kernel

theorem ok_root_4_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_6.r T5_1.r suffix4261 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_6.r T5_1.r ([0, 1580270420348661766, 2129876271074500614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_4_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_6.l T5_1.l suffix4264 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_4_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_6.l T5_1.r suffix4264 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_4_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_6.r T5_1.l suffix4264 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_4_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_6.r T5_1.r suffix4264 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_4_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_6.l T5_1.l suffix4264 = some suffix4265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_6.l T5_1.l ([1895355115231813638] ++ tail) = some tail from by
      intro tail
      rfl) suffix4265
  | decide +kernel

theorem ok_root_4_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_6.l T5_1.r suffix4265 = some suffix4265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4265
  | decide +kernel

theorem ok_root_4_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_6.r T5_1.l suffix4265 = some suffix4265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4265
  | decide +kernel

theorem ok_root_4_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_6.r T5_1.r suffix4265 = some suffix4265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4265
  | decide +kernel

theorem ok_root_4_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_6.l T5_1.l suffix4265 = some suffix4267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_6.l T5_1.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4267
  | decide +kernel

theorem ok_root_4_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_6.l T5_1.r suffix4267 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_6.l T5_1.r ([332545090299045370] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_4_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_6.r T5_1.l suffix4268 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_4_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_6.r T5_1.r suffix4268 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_4_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_6.l T5_1.l suffix4268 = some suffix4276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_6.l T5_1.l ([0, 1796628015529066502, 2210923541461975046, 21, 756604012562571510, 1134905818663317510, 1580762494994784302, 1562457817069002758] ++ tail) = some tail from by
      intro tail
      rfl) suffix4276
  | decide +kernel

theorem ok_root_4_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_6.l T5_1.r suffix4276 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_6.l T5_1.r ([0, 2436165920013705286, 2580315794078203910, 1472676696584028430, 2076159269746090334, 2004101108815216766, 2373396467036405990, 1922842767334629382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_4_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_6.r T5_1.l suffix4284 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_4_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_6.r T5_1.r suffix4284 = some suffix4285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_6.r T5_1.r ([1035511019917017094] ++ tail) = some tail from by
      intro tail
      rfl) suffix4285
  | decide +kernel

theorem ok_root_4_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_6.v).add T5_1.v) T1_3 T2_11 T3_4 T4_6 T5_1 suffix3625 = some suffix4285 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_11 T3_4 T4_6 T5_1 suffix3626 = some suffix4285
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3663)
            · exact ok_root_4_6_1_b0
            · exact ok_root_4_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3665)
            · exact ok_root_4_6_1_b2
            · exact ok_root_4_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_4_6_1_b4
            · exact ok_root_4_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_4_6_1_b6
            · exact ok_root_4_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_4_6_1_b8
            · exact ok_root_4_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3910)
            · exact ok_root_4_6_1_b10
            · exact ok_root_4_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4152)
            · exact ok_root_4_6_1_b12
            · exact ok_root_4_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_4_6_1_b14
            · exact ok_root_4_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_4_6_1_b16
            · exact ok_root_4_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_4_6_1_b18
            · exact ok_root_4_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_4_6_1_b20
            · exact ok_root_4_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_4_6_1_b22
            · exact ok_root_4_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4267)
            · exact ok_root_4_6_1_b24
            · exact ok_root_4_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_4_6_1_b26
            · exact ok_root_4_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_4_6_1_b28
            · exact ok_root_4_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
            · exact ok_root_4_6_1_b30
            · exact ok_root_4_6_1_b31

theorem ok_root_4_6_2 : run_root_4_6 T5_2 suffix4285 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_2 ([0, 0, 0, 1859986633727681462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_6 : run_root_4_6 T5_6 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_8 : run_root_4_6 T5_8 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix4289 = some suffix4289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4289
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix3559 = some suffix4289 := by
  have h12 : allH [] run_root_4_6 suffix4289 = some suffix4289 := rfl
  have h11 := prepend (f := run_root_4_6) ok_root_4_6_11 h12
  have h10 := prepend (f := run_root_4_6) ok_root_4_6_10 h11
  have h9 := prepend (f := run_root_4_6) ok_root_4_6_9 h10
  have h8 := prepend (f := run_root_4_6) ok_root_4_6_8 h9
  have h7 := prepend (f := run_root_4_6) ok_root_4_6_7 h8
  have h6 := prepend (f := run_root_4_6) ok_root_4_6_6 h7
  have h5 := prepend (f := run_root_4_6) ok_root_4_6_5 h6
  have h4 := prepend (f := run_root_4_6) ok_root_4_6_4 h5
  have h3 := prepend (f := run_root_4_6) ok_root_4_6_3 h4
  have h2 := prepend (f := run_root_4_6) ok_root_4_6_2 h3
  have h1 := prepend (f := run_root_4_6) ok_root_4_6_1 h2
  have h0 := prepend (f := run_root_4_6) ok_root_4_6_0 h1
  exact h0

theorem ok_root_4_7 : run_root_4 T4_7 suffix4289 = some suffix4290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4290
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix4290 = some suffix4290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4290
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix4290 = some suffix4290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4290
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix4290 = some suffix4290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4290
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix4290 = some suffix4291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([6433970398661662] ++ tail) = some tail from by
      intro tail
      rfl) suffix4291
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix406 = some suffix4291 := by
  have h12 : allH [] run_root_4 suffix4291 = some suffix4291 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_11
