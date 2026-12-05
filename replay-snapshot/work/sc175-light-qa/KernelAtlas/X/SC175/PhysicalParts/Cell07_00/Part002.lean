import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_3.l suffix1895 = some suffix2245 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_2.r T4_3.r T5_3.l suffix1896 = some suffix2245
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
            · exact ok_root_2_3_3_b6_b0
            · exact ok_root_2_3_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
            · exact ok_root_2_3_3_b6_b2
            · exact ok_root_2_3_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
            · exact ok_root_2_3_3_b6_b4
            · exact ok_root_2_3_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_2_3_3_b6_b6
            · exact ok_root_2_3_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_2_3_3_b6_b8
            · exact ok_root_2_3_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_2_3_3_b6_b10
            · exact ok_root_2_3_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_2_3_3_b6_b12
            · exact ok_root_2_3_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
            · exact ok_root_2_3_3_b6_b14
            · exact ok_root_2_3_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_2_3_3_b6_b16
            · exact ok_root_2_3_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_2_3_3_b6_b18
            · exact ok_root_2_3_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
            · exact ok_root_2_3_3_b6_b20
            · exact ok_root_2_3_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_2_3_3_b6_b22
            · exact ok_root_2_3_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
            · exact ok_root_2_3_3_b6_b24
            · exact ok_root_2_3_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
            · exact ok_root_2_3_3_b6_b26
            · exact ok_root_2_3_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
            · exact ok_root_2_3_3_b6_b28
            · exact ok_root_2_3_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2244)
            · exact ok_root_2_3_3_b6_b30
            · exact ok_root_2_3_3_b6_b31

theorem ok_root_2_3_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_3.r suffix2245 = some suffix2253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_3.r ([0, 1174272414108546866, 1660036960497309650, 1543224733493434082, 1133581885356005466, 5, 1984577359537026290, 1561379749232170706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2253
  | decide +kernel

theorem ok_root_2_3_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_3.l suffix2253 = some suffix2253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2253
  | decide +kernel

theorem ok_root_2_3_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_3.r suffix2253 = some suffix2253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2253
  | decide +kernel

theorem ok_root_2_3_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_3.l suffix2253 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_3.l ([8134092842663182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_2_3_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_3.r suffix2254 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_2_3_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_3.l suffix2254 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_3.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_2_3_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_3.r suffix2255 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_2_3_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_3.l suffix2255 = some suffix2269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_3.l ([0, 7941360463023254, 8257479140903802, 9, 9, 8231459759328194, 431332596198431282, 9, 8776155901213162, 9, 9, 719835110068304082, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2269
  | decide +kernel

theorem ok_root_2_3_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_3.r suffix2269 = some suffix2270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_3.r ([1106569014965057978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2270
  | decide +kernel

theorem ok_root_2_3_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_3.l suffix2270 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_3.l ([2002186596601199066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_2_3_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_3.r suffix2271 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_2_3_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_3.l suffix2271 = some suffix2272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_3.l ([1948947230417221322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2272
  | decide +kernel

theorem ok_root_2_3_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_3.r suffix2272 = some suffix2272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2272
  | decide +kernel

theorem ok_root_2_3_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_3.l suffix2272 = some suffix2273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_3.l ([2578084768318175570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2273
  | decide +kernel

theorem ok_root_2_3_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_3.r suffix2273 = some suffix2273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2273
  | decide +kernel

theorem ok_root_2_3_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_3.l suffix2273 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_3.l ([0, 2263773650198983714, 2417321918601359894, 5, 2758615850343723902, 5, 2831244435243659574, 2534016119308546630, 1660502526362711738, 1814129899380667450, 2191417426824582682, 9, 2300127610794930998, 2047873770047124506, 3092382767745331254, 2759327544174965166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_2_3_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_3.r suffix2289 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_3.r ([2299811595237815618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_2_3_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_3.l suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_2_3_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_3.r suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_2_3_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_3.l suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_2_3_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_3.r suffix2290 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_2_3_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_3.l suffix2290 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_3.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_2_3_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_3.r suffix2291 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_2_3_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_3.l suffix2291 = some suffix2295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_3.l ([0, 9, 1615919228240524690, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2295
  | decide +kernel

theorem ok_root_2_3_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_3.r suffix2295 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_3.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_2_3_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_3.v).add T5_3.v) T1_7 T2_0 T3_2 T4_3 T5_3 suffix1867 = some suffix2296 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_2 T4_3 T5_3 suffix1868 = some suffix2296
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
            · exact ok_root_2_3_3_b0
            · exact ok_root_2_3_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
            · exact ok_root_2_3_3_b2
            · exact ok_root_2_3_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
            · exact ok_root_2_3_3_b4
            · exact ok_root_2_3_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
            · exact ok_root_2_3_3_b6
            · exact ok_root_2_3_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_2_3_3_b8
            · exact ok_root_2_3_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_2_3_3_b10
            · exact ok_root_2_3_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
            · exact ok_root_2_3_3_b12
            · exact ok_root_2_3_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_2_3_3_b14
            · exact ok_root_2_3_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_2_3_3_b16
            · exact ok_root_2_3_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_2_3_3_b18
            · exact ok_root_2_3_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_2_3_3_b20
            · exact ok_root_2_3_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
            · exact ok_root_2_3_3_b22
            · exact ok_root_2_3_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_2_3_3_b24
            · exact ok_root_2_3_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_2_3_3_b26
            · exact ok_root_2_3_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_2_3_3_b28
            · exact ok_root_2_3_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
            · exact ok_root_2_3_3_b30
            · exact ok_root_2_3_3_b31

theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix2296 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix2297 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_2_3_6 : run_root_2_3 T5_6 suffix2297 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix2297 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix2297 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix2297 = some suffix2297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2297
  | decide +kernel

theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix2297 = some suffix2298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2298
  | decide +kernel

theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix2298 = some suffix2299 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_11 ([4247611338258144654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2299
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix94 = some suffix2299 := by
  have h12 : allH [] run_root_2_3 suffix2299 = some suffix2299 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_4.v).add v.v) T1_7 T2_0 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix2299 = some suffix2299 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2299
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix2299 = some suffix2300 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2300
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix2300 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([0, 1270010725160888446, 2678652225556035714, 0, 2210216291512362946, 1598404040753792602, 2021434542755792362, 0, 163, 163, 163, 163, 163, 163, 771, 163, 163, 163, 771, 163, 163, 163, 771, 163, 163, 163, 771, 163, 163, 163, 771, 163, 163, 163, 163, 163, 163, 771, 163, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 2651423919694415602, 2327626541034800426, 13, 603478087625845098, 1922012303966030506, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 477377247206820586, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 2156225872684288162, 1526381631347468170, 13, 2435880057163944614, 13, 3146705529194595338, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 13, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 13, 2922040118861762990, 1724583994755183954, 2633484287577646690, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 13, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 167, 163, 163, 167, 163, 13, 2390826468905079758, 0, 2426600179791906106, 1877398519617480434, 2885914564961919630, 13, 2614964113651542866, 0, 1161255810585619726, 45032317728762950, 702557202453653994, 13, 1247492833895651114, 1832582425141470698, 13, 13, 0, 13, 13, 3218922078996074502, 3210112388467961862, 13, 13, 2976320868293971974, 13, 13, 13, 3137883047445127894, 0, 2373093544643220174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_2_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_4.l T5_3.l suffix2516 = some suffix2517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_4.l T5_3.l ([558257587435337466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2517
  | decide +kernel

theorem ok_root_2_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_4.l T5_3.r suffix2517 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_4.l T5_3.r ([251671555161978482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_2_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_4.r T5_3.l suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_4.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_2_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_4.r T5_3.r suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_2_4_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix2519 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.l ([0, 163, 603479189994944090, 1098874200987547130, 873694708616508914, 163, 163, 163, 463, 163, 171133857628272674, 657521720821938074, 441349401969366938, 163, 163, 163, 513407146113185554, 163, 1211297902333260858, 1589766388539069326, 1364586887611593638, 163, 163, 163, 1607596781296677606, 163, 657522411234555386, 1143910274411476322, 163, 163, 163, 1053838882354672802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_2_4_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix2551 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.r ([891279235673486754] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_2_4_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix2552 = some suffix2553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.l ([1391607987888952426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2553
  | decide +kernel

theorem ok_root_2_4_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix2553 = some suffix2554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.r ([972756617118348362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2554
  | decide +kernel

theorem ok_root_2_4_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix2554 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.l ([0, 163, 163, 163, 355, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_2_4_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix2587 = some suffix2620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.r ([0, 355, 355, 355, 463, 355, 355, 355, 355, 463, 463, 463, 463, 463, 463, 463, 463, 355, 355, 355, 355, 355, 355, 355, 355, 1201764019011056970, 463, 463, 463, 163, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix2620
  | decide +kernel

theorem ok_root_2_4_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix2620 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.l ([0, 1670751905702392930, 463, 1904640019439387882, 463, 771, 463, 2120742432884442186, 463, 1107881426104153682, 463, 1337511921656432162, 1071852800590542306, 771, 463, 771, 463, 2238064721128927694, 1994923598166356366, 2345896025764598486, 2130136659528585590, 771, 355, 771, 2391283942473855014, 1679838372546777966, 1427637342473982822, 1895782353489605606, 1616788132147704670, 163, 771, 771, 1796932194401120846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_2_4_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix2653 = some suffix2686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.r ([0, 463, 463, 463, 463, 355, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 355, 355, 463, 463, 463, 463, 1400607051536659302, 463, 463, 463, 463, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix2686
  | decide +kernel

theorem ok_root_2_4_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix2686 = some suffix2687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.l ([144112062517721250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2687
  | decide +kernel

theorem ok_root_2_4_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix2687 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.r ([8855441073150034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel

theorem ok_root_2_4_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix2688 = some suffix2689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.l ([639507305065617258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2689
  | decide +kernel

theorem ok_root_2_4_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix2689 = some suffix2690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.r ([225177061746808658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2690
  | decide +kernel

theorem ok_root_2_4_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix2690 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.l ([0, 163, 163, 163, 153119570771064898, 163, 163, 163, 163, 163, 8556417421335050, 8977660116879834, 8811074915883386, 163, 163, 163, 8802467566623066, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 315249097201850210, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_2_4_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix2723 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.r ([521887935775971210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_2_4_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix2724 = some suffix2725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.l ([846673153994536586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2725
  | decide +kernel

theorem ok_root_2_4_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix2725 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.r ([423335805683955258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_2_4_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix2726 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.l ([2039660862049874454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_2_4_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix2727 = some suffix2728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.r ([1814209090180608806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2728
  | decide +kernel

theorem ok_root_2_4_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix2728 = some suffix2729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.l ([2310139907160297710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2729
  | decide +kernel

theorem ok_root_2_4_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix2729 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.r ([1994642646873665990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_2_4_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix2730 = some suffix2763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.l ([0, 163, 163, 163, 2327654065728647454, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 2507446670715777254, 2768865778718265350, 2606727743496253486, 163, 163, 163, 2795615276932993030, 163, 163, 163, 2255631716133630262, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix2763
  | decide +kernel

theorem ok_root_2_4_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix2763 = some suffix2764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.r ([2174171965537907294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2764
  | decide +kernel

theorem ok_root_2_4_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix2764 = some suffix2765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.l ([2661095712111800326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2765
  | decide +kernel

theorem ok_root_2_4_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix2765 = some suffix2766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.r ([2318629548981219558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2766
  | decide +kernel

theorem ok_root_2_4_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix2766 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.l ([1175356830071649466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_2_4_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix2767 = some suffix2768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.r ([1080403988752364914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2768
  | decide +kernel

theorem ok_root_2_4_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix2768 = some suffix2769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.l ([1580759214844597150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2769
  | decide +kernel

theorem ok_root_2_4_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix2769 = some suffix2769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2769
  | decide +kernel

theorem ok_root_2_4_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix2769 = some suffix2802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 828659248563983642, 163, 163, 163, 163, 163, 163, 163, 1868515696443388486, 163, 163, 163, 163, 163, 1265069037038072906, 1580759686905328254, 1427374064841782126, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix2802
  | decide +kernel

theorem ok_root_2_4_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix2802 = some suffix2803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.r ([1480943215417750666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2803
  | decide +kernel

theorem ok_root_2_4_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix2803 = some suffix2804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.l ([1905018619683647966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2804
  | decide +kernel

theorem ok_root_2_4_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix2804 = some suffix2805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.r ([1616358406673658670] ++ tail) = some tail from by
      intro tail
      rfl) suffix2805
  | decide +kernel

theorem ok_root_2_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_4.l T5_3.l suffix2518 = some suffix2805 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_2.r T4_4.l T5_3.l suffix2519 = some suffix2805
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2686)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_2_4_3_b4_b0
            · exact ok_root_2_4_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_2_4_3_b4_b2
            · exact ok_root_2_4_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
            · exact ok_root_2_4_3_b4_b4
            · exact ok_root_2_4_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
            · exact ok_root_2_4_3_b4_b6
            · exact ok_root_2_4_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2690)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2687)
            · exact ok_root_2_4_3_b4_b8
            · exact ok_root_2_4_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
            · exact ok_root_2_4_3_b4_b10
            · exact ok_root_2_4_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
            · exact ok_root_2_4_3_b4_b12
            · exact ok_root_2_4_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
            · exact ok_root_2_4_3_b4_b14
            · exact ok_root_2_4_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2766)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
            · exact ok_root_2_4_3_b4_b16
            · exact ok_root_2_4_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
            · exact ok_root_2_4_3_b4_b18
            · exact ok_root_2_4_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
            · exact ok_root_2_4_3_b4_b20
            · exact ok_root_2_4_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
            · exact ok_root_2_4_3_b4_b22
            · exact ok_root_2_4_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_2_4_3_b4_b24
            · exact ok_root_2_4_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
            · exact ok_root_2_4_3_b4_b26
            · exact ok_root_2_4_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
            · exact ok_root_2_4_3_b4_b28
            · exact ok_root_2_4_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
            · exact ok_root_2_4_3_b4_b30
            · exact ok_root_2_4_3_b4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
