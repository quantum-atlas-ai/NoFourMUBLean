import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.l T5_9.l.r suffix2143 = some suffix2144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.l T5_9.l.r ([8494562052467458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2144
  | decide +kernel

theorem ok_root_8_7_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.l suffix2144 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.l ([0, 223, 223, 223, 855, 223, 223, 223, 223, 223, 8451130500549282, 223, 8301862972279546, 223, 223, 223, 223, 223, 855, 223, 855, 223, 223, 223, 223, 223, 855, 223, 855, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_8_7_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.r suffix2177 = some suffix2178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.r ([8327813839563650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2178
  | decide +kernel

theorem ok_root_8_7_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_9.l suffix1839 = some suffix2178 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_7.r T5_9.l suffix1840 = some suffix2178
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2043)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
            · exact ok_root_8_7_9_b6_b0
            · exact ok_root_8_7_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
            · exact ok_root_8_7_9_b6_b2
            · exact ok_root_8_7_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
            · exact ok_root_8_7_9_b6_b4
            · exact ok_root_8_7_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
            · exact ok_root_8_7_9_b6_b6
            · exact ok_root_8_7_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
            · exact ok_root_8_7_9_b6_b8
            · exact ok_root_8_7_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
            · exact ok_root_8_7_9_b6_b10
            · exact ok_root_8_7_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
            · exact ok_root_8_7_9_b6_b12
            · exact ok_root_8_7_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_8_7_9_b6_b14
            · exact ok_root_8_7_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
            · exact ok_root_8_7_9_b6_b16
            · exact ok_root_8_7_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
            · exact ok_root_8_7_9_b6_b18
            · exact ok_root_8_7_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_8_7_9_b6_b20
            · exact ok_root_8_7_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
            · exact ok_root_8_7_9_b6_b22
            · exact ok_root_8_7_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
            · exact ok_root_8_7_9_b6_b24
            · exact ok_root_8_7_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
            · exact ok_root_8_7_9_b6_b26
            · exact ok_root_8_7_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2143)
            · exact ok_root_8_7_9_b6_b28
            · exact ok_root_8_7_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2177)
            · exact ok_root_8_7_9_b6_b30
            · exact ok_root_8_7_9_b6_b31

theorem ok_root_8_7_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_9.r suffix2178 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_9.r ([8204325325777826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_8_7_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_9.l suffix2179 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_8_7_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_9.r suffix2179 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_8_7_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_9.l suffix2179 = some suffix2180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_9.l ([8258423345908314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2180
  | decide +kernel

theorem ok_root_8_7_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_9.r suffix2180 = some suffix2180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2180
  | decide +kernel

theorem ok_root_8_7_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_9.l suffix2180 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_9.l ([252199433439089674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_8_7_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_9.r suffix2181 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_8_7_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_9.l suffix2181 = some suffix2191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_9.l ([0, 674755648725358610, 882702839312970874, 666398862138561962, 153120059843803154, 8284631202847442, 8793963598186810, 8565745662376466, 8459883710950074, 332833843456637042] ++ tail) = some tail from by
      intro tail
      rfl) suffix2191
  | decide +kernel

theorem ok_root_8_7_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_9.r suffix2191 = some suffix2191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2191
  | decide +kernel

theorem ok_root_8_7_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_9.l suffix2191 = some suffix2192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2192
  | decide +kernel

theorem ok_root_8_7_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_9.r suffix2192 = some suffix2192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2192
  | decide +kernel

theorem ok_root_8_7_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_9.l suffix2192 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_8_7_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_9.r suffix2193 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_8_7_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_9.l suffix2193 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_9.l ([8029005330410210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_8_7_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_9.r suffix2194 = some suffix2194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2194
  | decide +kernel

theorem ok_root_8_7_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_9.l suffix2194 = some suffix2209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_9.l ([0, 21, 21, 8143182455696518, 21, 8011507038039262, 21, 21, 21, 8239982110231498, 21, 8125898853452838, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2209
  | decide +kernel

theorem ok_root_8_7_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_9.r suffix2209 = some suffix2210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2210
  | decide +kernel

theorem ok_root_8_7_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_9.l suffix2210 = some suffix2210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2210
  | decide +kernel

theorem ok_root_8_7_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_9.r suffix2210 = some suffix2210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2210
  | decide +kernel

theorem ok_root_8_7_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_9.l suffix2210 = some suffix2210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2210
  | decide +kernel

theorem ok_root_8_7_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_9.r suffix2210 = some suffix2210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2210
  | decide +kernel

theorem ok_root_8_7_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_9.l suffix2210 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_9.l ([8222604823677442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_8_7_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_9.r suffix2211 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_8_7_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_9.l suffix2211 = some suffix2212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_9.l ([8284382857489226] ++ tail) = some tail from by
      intro tail
      rfl) suffix2212
  | decide +kernel

theorem ok_root_8_7_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_9.r suffix2212 = some suffix2212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2212
  | decide +kernel

theorem ok_root_8_7_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_7.v).add T5_9.v) T1_5 T2_0 T3_8 T4_7 T5_9 suffix1813 = some suffix2212 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_8 T4_7 T5_9 suffix1814 = some suffix2212
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_8_7_9_b0
            · exact ok_root_8_7_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_8_7_9_b2
            · exact ok_root_8_7_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
            · exact ok_root_8_7_9_b4
            · exact ok_root_8_7_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
            · exact ok_root_8_7_9_b6
            · exact ok_root_8_7_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
            · exact ok_root_8_7_9_b8
            · exact ok_root_8_7_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_8_7_9_b10
            · exact ok_root_8_7_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
            · exact ok_root_8_7_9_b12
            · exact ok_root_8_7_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_8_7_9_b14
            · exact ok_root_8_7_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
            · exact ok_root_8_7_9_b16
            · exact ok_root_8_7_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_8_7_9_b18
            · exact ok_root_8_7_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_8_7_9_b20
            · exact ok_root_8_7_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
            · exact ok_root_8_7_9_b22
            · exact ok_root_8_7_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
            · exact ok_root_8_7_9_b24
            · exact ok_root_8_7_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
            · exact ok_root_8_7_9_b26
            · exact ok_root_8_7_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_8_7_9_b28
            · exact ok_root_8_7_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
            · exact ok_root_8_7_9_b30
            · exact ok_root_8_7_9_b31

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix2212 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix123 = some suffix2213 := by
  have h12 : allH [] run_root_8_7 suffix2213 = some suffix2213 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_8.v).add v.v) T1_5 T2_0 T3_8 T4_8 v

theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix2213 = some suffix2213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2213
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix2213 = some suffix2214 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2214
  | decide +kernel

theorem ok_root_8_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_8.l suffix2215 = some suffix2215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2215
  | decide +kernel

theorem ok_root_8_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_8.r suffix2215 = some suffix2219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_8.r ([0, 13, 943912302748265154, 205717822405004454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2219
  | decide +kernel

theorem ok_root_8_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_8.l suffix2219 = some suffix2219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2219
  | decide +kernel

theorem ok_root_8_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_8.r suffix2219 = some suffix2219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2219
  | decide +kernel

theorem ok_root_8_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_8.l suffix2219 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_8.l ([0, 13, 3814556965088790370, 4156831188426319018, 3197564348487912098, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_8_8_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.l suffix2226 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.l ([2477868196362283314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_8_8_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.r suffix2227 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.r ([0, 1650186182420457938, 1042885984383871602, 1767112681324341794, 1227304947996822170, 223, 1078791747769641602, 2009876327522069042, 1290161974762351298, 1713491431973230802, 1218614193342732658, 1353519949333662138, 223, 1272604646672824618, 2001299801818220794, 1425463271471716762, 1033483347489835986, 855, 13, 754638127715011590, 223, 855, 1325689849745181774, 700471941502954646, 13, 736905015203875594, 943868348052900626, 223, 223, 1425102958075030226, 907769259599129410] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_8_8_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.l suffix2258 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_8_8_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.r suffix2258 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.r ([1461184351263509282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_8_8_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.l suffix2259 = some suffix2292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.l ([0, 223, 223, 3571362833824237594, 3305650893346760922, 223, 223, 3751506493012977610, 3598384363086866506, 223, 223, 13, 3161931554665269154, 223, 223, 3859593098340542130, 667, 223, 223, 13, 2549459598056491842, 223, 223, 3404729544959584658, 3053449185947241194, 223, 223, 13, 2378718635874511410, 223, 223, 3413737027120605394, 2909615626809067994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2292
  | decide +kernel

theorem ok_root_8_8_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.r suffix2292 = some suffix2325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.r ([0, 223, 511, 2486708269966879218, 1451931179231677202, 223, 511, 667, 511, 223, 223, 2361130624278775938, 1578392265014909274, 223, 223, 667, 667, 223, 223, 1631494931742821518, 637184318495903134, 223, 223, 2144346737934421158, 753820769927941862, 223, 223, 1577882546885741330, 898639043891014554, 223, 223, 667, 667] ++ tail) = some tail from by
      intro tail
      rfl) suffix2325
  | decide +kernel

theorem ok_root_8_8_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.l suffix2325 = some suffix2326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.l ([3341679527257450906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2326
  | decide +kernel

theorem ok_root_8_8_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.r suffix2326 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.r ([1964734803901606850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_8_8_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.l suffix2327 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.l ([2262631665378539418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_8_8_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.r suffix2328 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.r ([1371780543958538482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_8_8_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.l suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_8_8_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.r suffix2329 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_8_8_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.l suffix2330 = some suffix2331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.l ([3207556803012375938] ++ tail) = some tail from by
      intro tail
      rfl) suffix2331
  | decide +kernel

theorem ok_root_8_8_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.r suffix2331 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.r ([0, 223, 223, 2298546078828623714, 1695705551493855282, 223, 223, 667, 667, 223, 1732147477122373226, 9, 9, 223, 223, 2703905109405259074, 2047030165455181370, 223, 223, 1650300454320351642, 1105953954173233722, 223, 223, 223, 667, 223, 223, 9, 9, 223, 223, 1947581889933055994, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_8_8_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.l suffix2364 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.l ([3135270424656283610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_8_8_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.r suffix2365 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.r ([1992582607345183018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_8_8_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.l suffix2366 = some suffix2367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.l ([1217647550973226174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2367
  | decide +kernel

theorem ok_root_8_8_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.r suffix2367 = some suffix2368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.r ([79485340551163286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2368
  | decide +kernel

theorem ok_root_8_8_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.l suffix2368 = some suffix2368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2368
  | decide +kernel

theorem ok_root_8_8_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.r suffix2368 = some suffix2369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.r ([664539815607790862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2369
  | decide +kernel

theorem ok_root_8_8_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.l suffix2369 = some suffix2392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.l ([0, 223, 223, 13, 223, 223, 13, 2315202049204170078, 223, 223, 13, 223, 223, 13, 2072438677301906510, 223, 13, 223, 13, 223, 223, 223, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2392
  | decide +kernel

theorem ok_root_8_8_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.r suffix2392 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.r ([0, 223, 223, 888840797894291102, 7049772303216470, 223, 223, 1271189369928314630, 213925050210414590, 223, 223, 871186875654958374, 286439817177722222, 223, 223, 223, 70144138869444302, 223, 855, 13, 7269297124437758, 223, 223, 690787753319870462, 16100626359873534, 223, 223, 13, 7427609317363238, 223, 223, 285807048511918046, 7322056452435662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_8_8_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.l suffix2425 = some suffix2426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.l ([2324420354159234246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2426
  | decide +kernel

theorem ok_root_8_8_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.r suffix2426 = some suffix2427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.r ([709013403093421822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2427
  | decide +kernel

theorem ok_root_8_8_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.l suffix2427 = some suffix2428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2428
  | decide +kernel

theorem ok_root_8_8_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.r suffix2428 = some suffix2429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.r ([565988114509359986] ++ tail) = some tail from by
      intro tail
      rfl) suffix2429
  | decide +kernel

theorem ok_root_8_8_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.l suffix2429 = some suffix2429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2429
  | decide +kernel

theorem ok_root_8_8_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.r suffix2429 = some suffix2430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.r ([952981005934513002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2430
  | decide +kernel

theorem ok_root_8_8_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.l suffix2430 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.l ([0, 223, 223, 13, 223, 223, 13, 223, 223, 223, 223, 13, 223, 223, 223, 13, 223, 223, 223, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_8_8_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.r suffix2450 = some suffix2483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.r ([0, 223, 223, 223, 574757948101487586, 223, 223, 223, 223, 223, 223, 13, 817987383502736058, 223, 223, 223, 223, 223, 223, 13, 70592335887019334, 223, 223, 223, 223, 223, 223, 13, 367820986351627266, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix2483
  | decide +kernel

theorem ok_root_8_8_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.l suffix2483 = some suffix2484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.l ([2019050575234509570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2484
  | decide +kernel

theorem ok_root_8_8_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.r suffix2484 = some suffix2485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.r ([1069828503209864130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2485
  | decide +kernel

theorem ok_root_8_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_8.r suffix2225 = some suffix2485 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_8.l T5_8.r suffix2226 = some suffix2485
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_8_8_8_b5_b0
            · exact ok_root_8_8_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
            · exact ok_root_8_8_8_b5_b2
            · exact ok_root_8_8_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_8_8_8_b5_b4
            · exact ok_root_8_8_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
            · exact ok_root_8_8_8_b5_b6
            · exact ok_root_8_8_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_8_8_8_b5_b8
            · exact ok_root_8_8_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
            · exact ok_root_8_8_8_b5_b10
            · exact ok_root_8_8_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
            · exact ok_root_8_8_8_b5_b12
            · exact ok_root_8_8_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_8_8_8_b5_b14
            · exact ok_root_8_8_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
            · exact ok_root_8_8_8_b5_b16
            · exact ok_root_8_8_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
            · exact ok_root_8_8_8_b5_b18
            · exact ok_root_8_8_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_8_8_8_b5_b20
            · exact ok_root_8_8_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
            · exact ok_root_8_8_8_b5_b22
            · exact ok_root_8_8_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
            · exact ok_root_8_8_8_b5_b24
            · exact ok_root_8_8_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
            · exact ok_root_8_8_8_b5_b26
            · exact ok_root_8_8_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2450)
            · exact ok_root_8_8_8_b5_b28
            · exact ok_root_8_8_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2484)
            · exact ok_root_8_8_8_b5_b30
            · exact ok_root_8_8_8_b5_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_00
