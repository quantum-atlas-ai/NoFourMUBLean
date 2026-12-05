import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.l suffix2280 = some suffix2313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.l ([0, 331, 3173727127461823302, 275, 3173832680444133998, 275, 3083611154608366682, 275, 275, 3583361179590213926, 3475309972913603102, 3565496314486267942, 3461913523098444102, 275, 3443688018691359534, 275, 275, 331, 13, 2885782624031802006, 2921749848466547486, 275, 2795574292310377658, 275, 2795649058975482886, 331, 13, 3164887053748552062, 3155835874078851638, 275, 3083655134964638678, 275, 3074735896506155790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2313
  | decide +kernel

theorem ok_root_8_3_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.r suffix2313 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.r ([3011703093950743518] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_8_3_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_1.l suffix1975 = some suffix2314 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_3.r T5_1.l suffix1976 = some suffix2314
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
            · exact ok_root_8_3_1_b6_b0
            · exact ok_root_8_3_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_8_3_1_b6_b2
            · exact ok_root_8_3_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2076)
            · exact ok_root_8_3_1_b6_b4
            · exact ok_root_8_3_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
            · exact ok_root_8_3_1_b6_b6
            · exact ok_root_8_3_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2112)
            · exact ok_root_8_3_1_b6_b8
            · exact ok_root_8_3_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_8_3_1_b6_b10
            · exact ok_root_8_3_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
            · exact ok_root_8_3_1_b6_b12
            · exact ok_root_8_3_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
            · exact ok_root_8_3_1_b6_b14
            · exact ok_root_8_3_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_8_3_1_b6_b16
            · exact ok_root_8_3_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
            · exact ok_root_8_3_1_b6_b18
            · exact ok_root_8_3_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_8_3_1_b6_b20
            · exact ok_root_8_3_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
            · exact ok_root_8_3_1_b6_b22
            · exact ok_root_8_3_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_8_3_1_b6_b24
            · exact ok_root_8_3_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_8_3_1_b6_b26
            · exact ok_root_8_3_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
            · exact ok_root_8_3_1_b6_b28
            · exact ok_root_8_3_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_8_3_1_b6_b30
            · exact ok_root_8_3_1_b6_b31

theorem ok_root_8_3_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_1.r suffix2314 = some suffix2315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_1.r ([3047661522032321978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2315
  | decide +kernel

theorem ok_root_8_3_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_1.l suffix2315 = some suffix2315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2315
  | decide +kernel

theorem ok_root_8_3_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_1.r suffix2315 = some suffix2315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2315
  | decide +kernel

theorem ok_root_8_3_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_1.l suffix2315 = some suffix2316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_1.l ([3434821659543871494] ++ tail) = some tail from by
      intro tail
      rfl) suffix2316
  | decide +kernel

theorem ok_root_8_3_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_1.r suffix2316 = some suffix2316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2316
  | decide +kernel

theorem ok_root_8_3_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_1.l suffix2316 = some suffix2317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_1.l ([3815771661569746570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2317
  | decide +kernel

theorem ok_root_8_3_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_1.r suffix2317 = some suffix2317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2317
  | decide +kernel

theorem ok_root_8_3_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_1.l suffix2317 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_1.l ([0, 3816959786166616070, 4275271581000213302, 4302759268372840454, 4123186436861935886, 3466417260089540614, 3565065306481033886, 3583369975867801694, 3380831137795572270, 3736026745575784454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_8_3_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_1.r suffix2327 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_8_3_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_1.l suffix2327 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_1.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_8_3_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_1.r suffix2328 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_8_3_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_1.l suffix2328 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_1.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_8_3_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_1.r suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_8_3_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_1.l suffix2329 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_1.l ([2335969635396192194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_8_3_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_1.r suffix2330 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_8_3_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_1.l suffix2330 = some suffix2345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_1.l ([0, 13, 13, 2147271450038470290, 13, 2192412999311279442, 13, 13, 13, 2561426694021965106, 13, 2615593034760733654, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2345
  | decide +kernel

theorem ok_root_8_3_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_1.r suffix2345 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_1.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_8_3_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_1.l suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_8_3_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_1.r suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_8_3_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_1.l suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_8_3_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_1.r suffix2346 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_8_3_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_1.l suffix2346 = some suffix2347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_1.l ([2750142471691593138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2347
  | decide +kernel

theorem ok_root_8_3_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_1.r suffix2347 = some suffix2347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2347
  | decide +kernel

theorem ok_root_8_3_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_1.l suffix2347 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_1.l ([2867680264902402590] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_8_3_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_1.r suffix2348 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_8_3_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_3.v).add T5_1.v) T1_1 T2_4 T3_8 T4_3 T5_1 suffix1949 = some suffix2348 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_8 T4_3 T5_1 suffix1950 = some suffix2348
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
            · exact ok_root_8_3_1_b0
            · exact ok_root_8_3_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
            · exact ok_root_8_3_1_b2
            · exact ok_root_8_3_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
            · exact ok_root_8_3_1_b4
            · exact ok_root_8_3_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
            · exact ok_root_8_3_1_b6
            · exact ok_root_8_3_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
            · exact ok_root_8_3_1_b8
            · exact ok_root_8_3_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
            · exact ok_root_8_3_1_b10
            · exact ok_root_8_3_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
            · exact ok_root_8_3_1_b12
            · exact ok_root_8_3_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
            · exact ok_root_8_3_1_b14
            · exact ok_root_8_3_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_8_3_1_b16
            · exact ok_root_8_3_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
            · exact ok_root_8_3_1_b18
            · exact ok_root_8_3_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_8_3_1_b20
            · exact ok_root_8_3_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2345)
            · exact ok_root_8_3_1_b22
            · exact ok_root_8_3_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_8_3_1_b24
            · exact ok_root_8_3_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_8_3_1_b26
            · exact ok_root_8_3_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_8_3_1_b28
            · exact ok_root_8_3_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_8_3_1_b30
            · exact ok_root_8_3_1_b31

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix2348 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix2349 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix2349 = some suffix2355 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([0, 2306659603695269610, 613081974155769378, 1235406708495349106, 2765217509588440242, 7170862603900658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2355
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix123 = some suffix2355 := by
  have h12 : allH [] run_root_8_3 suffix2355 = some suffix2355 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_4.v).add v.v) T1_1 T2_4 T3_8 T4_4 v

theorem ok_root_8_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_0.l suffix2356 = some suffix2356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2356
  | decide +kernel

theorem ok_root_8_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_0.r suffix2356 = some suffix2360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_0.r ([0, 5, 3308695288166952966, 3039002034191929350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2360
  | decide +kernel

theorem ok_root_8_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_0.l suffix2360 = some suffix2360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2360
  | decide +kernel

theorem ok_root_8_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_0.r suffix2360 = some suffix2360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2360
  | decide +kernel

theorem ok_root_8_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_0.l suffix2360 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_0.l ([0, 5, 2019753704331482866, 3036916695781265894, 1354205567848871378, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_8_4_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.l suffix2367 = some suffix2368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.l ([2993040139627786406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2368
  | decide +kernel

theorem ok_root_8_4_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.r suffix2368 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.r ([0, 719, 719, 719, 719, 719, 719, 719, 719, 3465803013803053062, 3511005663892459526, 3425507768397910022, 3501691270667399174, 719, 3380252478962954246, 719, 2984744046502170630, 719, 5, 719, 719, 719, 719, 719, 5, 3290786245372964870, 3236725637870989318, 3164589149151293446, 719, 3110563726004621318, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_8_4_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.l suffix2399 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_8_4_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.r suffix2399 = some suffix2400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.r ([3110598979163123718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2400
  | decide +kernel

theorem ok_root_8_4_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.l suffix2400 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.l ([0, 275, 275, 2317131785298302290, 2506493831067677502, 275, 275, 275, 275, 275, 275, 5, 275, 275, 275, 275, 275, 275, 275, 5, 2164914438157628150, 275, 275, 275, 275, 275, 275, 5, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_8_4_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.r suffix2433 = some suffix2466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.r ([0, 275, 275, 719, 719, 275, 275, 275, 275, 275, 275, 275, 719, 275, 275, 275, 275, 275, 275, 719, 719, 275, 275, 275, 275, 275, 275, 275, 719, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2466
  | decide +kernel

theorem ok_root_8_4_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.l suffix2466 = some suffix2467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.l ([2308581815377318694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2467
  | decide +kernel

theorem ok_root_8_4_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.r suffix2467 = some suffix2468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.r ([2759477018184445958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2468
  | decide +kernel

theorem ok_root_8_4_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.l suffix2468 = some suffix2469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.l ([3397985660344619014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2469
  | decide +kernel

theorem ok_root_8_4_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.r suffix2469 = some suffix2470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.r ([3443355110077411334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2470
  | decide +kernel

theorem ok_root_8_4_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.l suffix2470 = some suffix2470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2470
  | decide +kernel

theorem ok_root_8_4_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.r suffix2470 = some suffix2471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2471
  | decide +kernel

theorem ok_root_8_4_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.l suffix2471 = some suffix2494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.l ([0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2494
  | decide +kernel

theorem ok_root_8_4_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.r suffix2494 = some suffix2527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.r ([0, 275, 275, 275, 3627756652984446982, 275, 275, 275, 275, 275, 275, 1, 1, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 1, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2527
  | decide +kernel

theorem ok_root_8_4_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.l suffix2527 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.l ([3136821634656808966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_8_4_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.r suffix2528 = some suffix2529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.r ([3236225277964275718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2529
  | decide +kernel

theorem ok_root_8_4_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.l suffix2529 = some suffix2530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.l ([2462691668852207638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2530
  | decide +kernel

theorem ok_root_8_4_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.r suffix2530 = some suffix2531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.r ([2796062637806735366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2531
  | decide +kernel

theorem ok_root_8_4_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.l suffix2531 = some suffix2531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2531
  | decide +kernel

theorem ok_root_8_4_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.r suffix2531 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.r ([2831907257702526982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_8_4_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.l suffix2532 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.l ([0, 5, 275, 5, 275, 275, 5, 275, 275, 275, 5, 275, 275, 275, 275, 5, 5, 275, 5, 5, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_8_4_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.r suffix2555 = some suffix2588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.r ([0, 275, 703, 2093835999082705174, 719, 275, 275, 275, 275, 275, 275, 2678864163546886150, 719, 275, 275, 275, 275, 1742888750284395134, 703, 5, 2183986341513376238, 275, 275, 1319550968781337534, 1688845503375495982, 2337099932684079302, 2525908069807862270, 5, 2598088808980623566, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2588
  | decide +kernel

theorem ok_root_8_4_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.l suffix2588 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.l ([1796116033438741094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_8_4_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.r suffix2589 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.r ([2246949547764658182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_8_4_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.l suffix2590 = some suffix2591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2591
  | decide +kernel

theorem ok_root_8_4_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.r suffix2591 = some suffix2592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.r ([3110756540985970694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2592
  | decide +kernel

theorem ok_root_8_4_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.l suffix2592 = some suffix2592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2592
  | decide +kernel

theorem ok_root_8_4_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.r suffix2592 = some suffix2593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.r ([3065676899002937350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2593
  | decide +kernel

theorem ok_root_8_4_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.l suffix2593 = some suffix2613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.l ([0, 275, 275, 5, 275, 275, 275, 275, 275, 275, 275, 275, 5, 275, 275, 275, 5, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2613
  | decide +kernel

theorem ok_root_8_4_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.r suffix2613 = some suffix2646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.r ([0, 275, 275, 275, 3119869215821254662, 275, 275, 275, 275, 275, 275, 5, 3290707157870309382, 275, 275, 275, 275, 275, 2886020118262919374, 5, 2931100197888217094, 275, 275, 275, 275, 5, 3165005938120798214, 5, 3119926201665343494, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2646
  | decide +kernel

theorem ok_root_8_4_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.l suffix2646 = some suffix2647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.l ([2705310720663842822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2647
  | decide +kernel

theorem ok_root_8_4_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.r suffix2647 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.r ([2885629795284242438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_8_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_0.r suffix2366 = some suffix2648 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_4.l T5_0.r suffix2367 = some suffix2648
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
            · exact ok_root_8_4_0_b5_b0
            · exact ok_root_8_4_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
            · exact ok_root_8_4_0_b5_b2
            · exact ok_root_8_4_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_8_4_0_b5_b4
            · exact ok_root_8_4_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
            · exact ok_root_8_4_0_b5_b6
            · exact ok_root_8_4_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
            · exact ok_root_8_4_0_b5_b8
            · exact ok_root_8_4_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
            · exact ok_root_8_4_0_b5_b10
            · exact ok_root_8_4_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_8_4_0_b5_b12
            · exact ok_root_8_4_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_8_4_0_b5_b14
            · exact ok_root_8_4_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2530)
            · exact ok_root_8_4_0_b5_b16
            · exact ok_root_8_4_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
            · exact ok_root_8_4_0_b5_b18
            · exact ok_root_8_4_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_8_4_0_b5_b20
            · exact ok_root_8_4_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
            · exact ok_root_8_4_0_b5_b22
            · exact ok_root_8_4_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_8_4_0_b5_b24
            · exact ok_root_8_4_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_8_4_0_b5_b26
            · exact ok_root_8_4_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2613)
            · exact ok_root_8_4_0_b5_b28
            · exact ok_root_8_4_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2647)
            · exact ok_root_8_4_0_b5_b30
            · exact ok_root_8_4_0_b5_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
