import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_11_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix2030 = some suffix2063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 259, 191, 191, 191, 259, 191, 259, 191, 259, 259, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2063
  | decide +kernel

theorem ok_root_2_11_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix2063 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

theorem ok_root_2_11_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix2094 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r ([0, 191, 191, 259, 191, 259, 191, 259, 191, 259, 191, 259, 259, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_2_11_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix2127 = some suffix2144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l ([0, 1223, 1223, 1223, 259, 259, 259, 259, 17, 1223, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2144
  | decide +kernel

theorem ok_root_2_11_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix2144 = some suffix2167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r ([0, 1223, 1223, 1223, 1223, 259, 1223, 259, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 259, 1223, 259, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix2167
  | decide +kernel

theorem ok_root_2_11_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix2167 = some suffix2172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2172
  | decide +kernel

theorem ok_root_2_11_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix2172 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r ([0, 1223, 1223, 1223, 1223, 259, 1223, 259, 1223, 1223, 1223, 5, 3906749935165363586, 1223, 259, 259, 259, 1223, 259, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_2_11_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix2193 = some suffix2226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2226
  | decide +kernel

theorem ok_root_2_11_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix2226 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 1223, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 1223, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_11_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix2259 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_2_11_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix2288 = some suffix2321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix2321
  | decide +kernel

theorem ok_root_2_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.r T4_11.r T5_6.r suffix1422 = some suffix2321 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_2.r T4_11.r T5_6.r suffix1423 = some suffix2321
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1891)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_2_11_6_b7_b0
            · exact ok_root_2_11_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_2_11_6_b7_b2
            · exact ok_root_2_11_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
            · exact ok_root_2_11_6_b7_b4
            · exact ok_root_2_11_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1650)
            · exact ok_root_2_11_6_b7_b6
            · exact ok_root_2_11_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_2_11_6_b7_b8
            · exact ok_root_2_11_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
            · exact ok_root_2_11_6_b7_b10
            · exact ok_root_2_11_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
            · exact ok_root_2_11_6_b7_b12
            · exact ok_root_2_11_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
            · exact ok_root_2_11_6_b7_b14
            · exact ok_root_2_11_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_2_11_6_b7_b16
            · exact ok_root_2_11_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1966)
            · exact ok_root_2_11_6_b7_b18
            · exact ok_root_2_11_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_2_11_6_b7_b20
            · exact ok_root_2_11_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_2_11_6_b7_b22
            · exact ok_root_2_11_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
            · exact ok_root_2_11_6_b7_b24
            · exact ok_root_2_11_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
            · exact ok_root_2_11_6_b7_b26
            · exact ok_root_2_11_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_2_11_6_b7_b28
            · exact ok_root_2_11_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_2_11_6_b7_b30
            · exact ok_root_2_11_6_b7_b31

theorem ok_root_2_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_6.l suffix2321 = some suffix2322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_6.l ([1445652570857113618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2322
  | decide +kernel

theorem ok_root_2_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_6.r suffix2322 = some suffix2323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_6.r ([2526515678721032742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2323
  | decide +kernel

theorem ok_root_2_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_6.l suffix2323 = some suffix2323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2323
  | decide +kernel

theorem ok_root_2_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_6.r suffix2323 = some suffix2324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_6.r ([2877795969477850490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2324
  | decide +kernel

theorem ok_root_2_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_6.l suffix2324 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_6.l ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_2_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_6.r suffix2327 = some suffix2336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_6.r ([0, 17, 17, 17, 1, 17, 1, 2004100440409731458, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2336
  | decide +kernel

theorem ok_root_2_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_6.l suffix2336 = some suffix2341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_6.l ([0, 8732031447518162, 8547374134443422, 8750061744835630, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2341
  | decide +kernel

theorem ok_root_2_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_6.r suffix2341 = some suffix2448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_6.r ([0, 1238485859084920914, 2489949641804891126, 1238485542182902610, 2624696991247517218, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 639507546035644714, 0, 17, 17, 17, 707, 707, 17, 17, 1, 17, 1, 1535723219358238042, 1, 1143912080181789874, 0, 707, 707, 707, 707, 707, 707, 707, 707, 2093492137350604594, 2822697044934780026, 707, 707, 707, 707, 707, 707, 1589484802969446242, 707, 707, 707, 1985687221312562602, 1670831595458668378, 3228399243607728446, 5, 3511312614050124994, 0, 17, 1256500025829730450, 17, 17, 259, 259, 259, 259, 259, 0, 17, 2453824087812932738, 1, 1, 1, 259, 1, 3254989832830624430, 1223, 1, 259, 259, 1899914890391327850, 0, 2696552275347113578, 3443793571589628734, 2939118069941385306, 3682044582043075786, 259, 259, 259, 259, 2066593684888782466, 1, 2363338679756126306, 707, 259, 1223, 259, 4221641492605781122, 259, 259, 259, 259, 2463313513301540870, 1, 3154930555838592978, 4014950563762774958, 1, 2796115269806023446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2448
  | decide +kernel

theorem ok_root_2_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_6.l suffix2448 = some suffix2449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_6.l ([3062239571426153594] ++ tail) = some tail from by
      intro tail
      rfl) suffix2449
  | decide +kernel

theorem ok_root_2_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_6.r suffix2449 = some suffix2452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_6.r ([0, 4165313483610526382, 4492025604054548486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2452
  | decide +kernel

theorem ok_root_2_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_6.l suffix2452 = some suffix2452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2452
  | decide +kernel

theorem ok_root_2_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_6.r suffix2452 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_6.r ([0, 5, 4608314541381632950, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_2_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_6.l suffix2456 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_6.l ([0, 810313677755489178, 2489487835913659690, 8901075383593418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_2_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_6.r suffix2460 = some suffix2469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_6.r ([0, 4133982868890194242, 4221608062825848838, 3309195744368251462, 3960320823103852550, 3472274167695638722, 1, 3039828405505355782, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2469
  | decide +kernel

theorem ok_root_2_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_6.l suffix2469 = some suffix2475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_6.l ([0, 5, 2462026433963374354, 5, 584055806752726462, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2475
  | decide +kernel

theorem ok_root_2_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_6.r suffix2475 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_6.r ([0, 3651120870857905382, 0, 1223, 259, 1223, 259, 1223, 259, 1223, 259, 1223, 5, 4607286248867501642, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 3295833093595730838, 4502885398254456858, 4607962904254706970, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 4607313396069548758, 4210873247871567426, 4076232649781015738, 4607840874190110902, 5, 4508110763525743850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_6.l suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_6.r suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_6.l suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_6.r suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_6.l suffix2634 = some suffix2635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_6.l ([1202459882592064946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2635
  | decide +kernel

theorem ok_root_2_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_6.r suffix2635 = some suffix2638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_6.r ([0, 1607783101389054230, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2638
  | decide +kernel

theorem ok_root_2_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_6.l suffix2638 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_6.l ([2025730343037834722] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_2_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_6.r suffix2639 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_6.r ([0, 1724877260357432030, 3304994194468868102, 2525405464150152286, 3412702259853660462, 4607594301152416622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_2_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_11.v).add T5_6.v) T1_3 T2_4 T3_2 T4_11 T5_6 suffix677 = some suffix2645 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_2 T4_11 T5_6 suffix678 = some suffix2645
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2448)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
            · exact ok_root_2_11_6_b0
            · exact ok_root_2_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_2_11_6_b2
            · exact ok_root_2_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
            · exact ok_root_2_11_6_b4
            · exact ok_root_2_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_2_11_6_b6
            · exact ok_root_2_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2322)
            · exact ok_root_2_11_6_b8
            · exact ok_root_2_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
            · exact ok_root_2_11_6_b10
            · exact ok_root_2_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
            · exact ok_root_2_11_6_b12
            · exact ok_root_2_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_2_11_6_b14
            · exact ok_root_2_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_2_11_6_b16
            · exact ok_root_2_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
            · exact ok_root_2_11_6_b18
            · exact ok_root_2_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_2_11_6_b20
            · exact ok_root_2_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
            · exact ok_root_2_11_6_b22
            · exact ok_root_2_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_11_6_b24
            · exact ok_root_2_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_11_6_b26
            · exact ok_root_2_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
            · exact ok_root_2_11_6_b28
            · exact ok_root_2_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
            · exact ok_root_2_11_6_b30
            · exact ok_root_2_11_6_b31

theorem ok_root_2_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_7.l suffix2646 = some suffix2649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_7.l ([0, 3898437892295024646, 4114065896369577990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2649
  | decide +kernel

theorem ok_root_2_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_7.r suffix2649 = some suffix2649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2649
  | decide +kernel

theorem ok_root_2_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_7.l suffix2649 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_7.l ([0, 4483676562060959750, 4276274051198468102, 4600321534959379166, 4609258665665413334, 3700577914918879638, 3754339635763610534, 4608951497892266198, 21, 4608459084521497534, 21, 4312566387796254726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_2_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_7.r suffix2661 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_7.r ([4564433732238884870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_2_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_7.l suffix2662 = some suffix2674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_7.l ([0, 1, 3655173705785335814, 3781019537603657734, 3398495455849705478, 1, 1, 1, 3924836044912738310, 3735667740278542342, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2674
  | decide +kernel

theorem ok_root_2_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_7.r suffix2674 = some suffix2675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_7.r ([3645920671200681990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2675
  | decide +kernel

theorem ok_root_2_11_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix2676 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4051164592979230726, 191, 191, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_2_11_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix2709 = some suffix2710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.r ([4060013793079123974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2710
  | decide +kernel

theorem ok_root_2_11_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix2710 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 3916143767326188562, 4267336577222263262, 191, 191, 191, 191, 191, 191, 191, 4608555665468195510, 191, 191, 191, 191, 191, 4609241099316330590, 4374816501875803118, 4609012461261701606, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_2_11_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix2743 = some suffix2744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.r ([4519046416288833542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2744
  | decide +kernel

theorem ok_root_2_11_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix2744 = some suffix2777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix2777
  | decide +kernel

theorem ok_root_2_11_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix2777 = some suffix2778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.r ([3870845445612642310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2778
  | decide +kernel

theorem ok_root_2_11_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix2778 = some suffix2811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix2811
  | decide +kernel

theorem ok_root_2_11_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix2811 = some suffix2844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.r ([0, 191, 191, 191, 4320791726251376646, 191, 191, 191, 4212705566837678086, 191, 4014986554285719558, 191, 4177001671620648966, 191, 3924914754785468422, 191, 4077896310339633158, 191, 191, 191, 4572562580318920710, 191, 191, 191, 191, 191, 4185806916991729670, 191, 4392787696232677382, 191, 191, 191, 4293691135331262470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2844
  | decide +kernel

theorem ok_root_2_11_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix2844 = some suffix2845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.l ([3736606960844972038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2845
  | decide +kernel

theorem ok_root_2_11_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.r suffix2845 = some suffix2846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.r ([3817276385004331014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2846
  | decide +kernel

theorem ok_root_2_11_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.l suffix2846 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.l ([3961470034317967782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_2_11_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.r suffix2847 = some suffix2848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.r ([4168398448764633094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2848
  | decide +kernel

theorem ok_root_2_11_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.l suffix2848 = some suffix2849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.l ([3434769689655304198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2849
  | decide +kernel

theorem ok_root_2_11_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.r suffix2849 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.r ([3664066461618249734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_2_11_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.l suffix2850 = some suffix2883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.l ([0, 191, 191, 707, 4087491658946863222, 191, 191, 707, 707, 707, 3637536316120064174, 707, 3655383589063107014, 707, 707, 707, 707, 191, 191, 707, 4564222729529827334, 191, 191, 707, 191, 3781475582544912654, 4006427114443784198, 707, 4294472523978170430, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix2883
  | decide +kernel

theorem ok_root_2_11_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.r suffix2883 = some suffix2884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.r ([3952094266023124998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2884
  | decide +kernel

theorem ok_root_2_11_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix2884 = some suffix2885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.l ([4536718518382862342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2885
  | decide +kernel

theorem ok_root_2_11_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix2885 = some suffix2886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.r ([4293664901620613126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2886
  | decide +kernel

theorem ok_root_2_11_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix2886 = some suffix2917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.l ([0, 191, 21, 4607962466059592914, 21, 191, 191, 191, 191, 1223, 4608775464530444606, 4608388522780484650, 4608538056119075502, 191, 191, 4608234904408638374, 4608415181148267062, 1223, 21, 21, 21, 1223, 21, 4607514500509517002, 21, 1223, 4607988794217571498, 1223, 21, 4607848339937248306, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2917
  | decide +kernel

theorem ok_root_2_11_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix2917 = some suffix2918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.r ([4608424268955525358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2918
  | decide +kernel

theorem ok_root_2_11_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix2918 = some suffix2950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 1223, 21, 191, 191, 4401154179447476230, 191, 191, 1223, 1, 259, 4536454850097569798, 259, 1, 259, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2950
  | decide +kernel

theorem ok_root_2_11_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix2950 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.r ([4131509295720947718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_2_11_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix2951 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4607391612632843378, 4607655314959721262, 191, 191, 259, 191, 259, 4608217826801762598, 259, 4607962817618657918, 259, 191, 259, 4607875096942567966] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_2_11_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix2984 = some suffix2985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.r ([4608288315704533038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2985
  | decide +kernel

theorem ok_root_2_11_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix2985 = some suffix2986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.l ([4060136822685507590] ++ tail) = some tail from by
      intro tail
      rfl) suffix2986
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
