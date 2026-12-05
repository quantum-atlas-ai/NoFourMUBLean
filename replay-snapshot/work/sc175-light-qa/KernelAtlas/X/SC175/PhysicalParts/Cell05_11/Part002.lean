import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_11.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_8.r suffix2126 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_8.r ([7788037052431422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_8_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_8.l suffix2127 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_8.l ([2199211777344936690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_8_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_8.r suffix2128 = some suffix2129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_8.r ([7383777164754422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2129
  | decide +kernel

theorem ok_root_8_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_7.v).add T5_8.v) T1_5 T2_11 T3_8 T4_7 T5_8 suffix164 = some suffix2129 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_11 T3_8 T4_7 T5_8 suffix165 = some suffix2129
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
            · exact ok_root_8_7_8_b0
            · exact ok_root_8_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix209)
            · exact ok_root_8_7_8_b2
            · exact ok_root_8_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
            · exact ok_root_8_7_8_b4
            · exact ok_root_8_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix277)
            · exact ok_root_8_7_8_b6
            · exact ok_root_8_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_8_7_8_b8
            · exact ok_root_8_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_8_7_8_b10
            · exact ok_root_8_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_8_7_8_b12
            · exact ok_root_8_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1386)
            · exact ok_root_8_7_8_b14
            · exact ok_root_8_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2121)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_8_7_8_b16
            · exact ok_root_8_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_8_7_8_b18
            · exact ok_root_8_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_8_7_8_b20
            · exact ok_root_8_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_8_7_8_b22
            · exact ok_root_8_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
            · exact ok_root_8_7_8_b24
            · exact ok_root_8_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2124)
            · exact ok_root_8_7_8_b26
            · exact ok_root_8_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_8_7_8_b28
            · exact ok_root_8_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
            · exact ok_root_8_7_8_b30
            · exact ok_root_8_7_8_b31

theorem ok_root_8_7_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_9.l suffix2130 = some suffix2133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_9.l ([0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2133
  | decide +kernel

theorem ok_root_8_7_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_9.r suffix2133 = some suffix2133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2133
  | decide +kernel

theorem ok_root_8_7_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_9.l suffix2133 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_9.l ([0, 21, 21, 21, 21, 0, 21, 915, 9, 915, 855, 855, 855, 855, 855, 915, 855, 855, 21, 0, 915, 915, 915, 915, 915, 915, 915, 915, 855, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_8_7_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_9.r suffix2164 = some suffix2165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2165
  | decide +kernel

theorem ok_root_8_7_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_9.l suffix2165 = some suffix2167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_9.l ([0, 8414475997371870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2167
  | decide +kernel

theorem ok_root_8_7_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_9.r suffix2167 = some suffix2167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2167
  | decide +kernel

theorem ok_root_8_7_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_9.l suffix2167 = some suffix2204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_9.l ([0, 34816666378559486, 187429618322972670, 7949076961017470, 21, 0, 915, 915, 915, 915, 592806138181926910, 21, 655549133121429502, 915, 915, 915, 915, 915, 322774895396536318, 915, 915, 915, 21, 915, 21, 915, 151717488882106366, 21, 250524362259193854, 21, 21, 647424340505140982, 592788331478204414, 8168738357759638, 21, 21, 223695927041515518] ++ tail) = some tail from by
      intro tail
      rfl) suffix2204
  | decide +kernel

theorem ok_root_8_7_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_9.r suffix2204 = some suffix2205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_9.r ([7922524828617838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2205
  | decide +kernel

theorem ok_root_8_7_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_9.l suffix2205 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_9.l ([0, 21, 21, 0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 21, 21, 21, 7941049878647834, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_8_7_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_9.r suffix2227 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_8_7_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_9.l suffix2227 = some suffix2334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_9.l ([0, 21, 21, 0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 21, 0, 855, 915, 915, 855, 855, 915, 915, 855, 855, 855, 915, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 21, 21, 21, 0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 21, 0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2334
  | decide +kernel

theorem ok_root_8_7_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_9.r suffix2334 = some suffix2335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2335
  | decide +kernel

theorem ok_root_8_7_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_9.l suffix2335 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_9.l ([0, 8924108135246714, 8555354553592854, 21, 459239627044985958, 54039517721659826, 8534189785736222, 21, 513406190451706346, 207161484070013626, 21, 21, 8502964156533934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_8_7_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_9.r suffix2348 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_8_7_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l suffix2349 = some suffix2382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 511, 511, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix2382
  | decide +kernel

theorem ok_root_8_7_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r suffix2382 = some suffix2383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r ([8291994810010702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2383
  | decide +kernel

theorem ok_root_8_7_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l suffix2383 = some suffix2416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l ([0, 855, 855, 915, 915, 511, 915, 915, 915, 511, 855, 855, 855, 511, 511, 511, 511, 855, 855, 855, 915, 855, 855, 7497176507744230, 915, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix2416
  | decide +kernel

theorem ok_root_8_7_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r suffix2416 = some suffix2417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r ([8081351989423294] ++ tail) = some tail from by
      intro tail
      rfl) suffix2417
  | decide +kernel

theorem ok_root_8_7_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l suffix2417 = some suffix2446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l ([0, 630007209090195038, 9, 511, 8660628638973582, 9, 1363324848373243278, 144066818015952758, 511, 855, 511, 511, 1327906589613087674, 801390052970261466, 511, 511, 855, 855, 8327033814744750, 818425082928963326, 9, 855, 855, 855, 855, 188892094528495534, 9, 215465808371957758, 8608006615727790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2446
  | decide +kernel

theorem ok_root_8_7_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r suffix2446 = some suffix2447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r ([8669415748586742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2447
  | decide +kernel

theorem ok_root_8_7_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l suffix2447 = some suffix2480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 250849199795863550, 8089951318068974, 367608993470234622, 7874833292529470, 791096128413114230, 26227109202927614, 772765559866548222, 124968149262565374, 855, 855, 855, 7949608388349550, 350086309324464126, 8309467381669630, 484755085747134462, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2480
  | decide +kernel

theorem ok_root_8_7_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r suffix2480 = some suffix2481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r ([8283121541426566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2481
  | decide +kernel

theorem ok_root_8_7_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l suffix2481 = some suffix2514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l ([0, 855, 855, 511, 855, 511, 855, 511, 511, 855, 855, 855, 855, 855, 855, 511, 511, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix2514
  | decide +kernel

theorem ok_root_8_7_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r suffix2514 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r ([8388854560508810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_8_7_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l suffix2515 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_8_7_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r suffix2548 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r ([8178203141581846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_8_7_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l suffix2549 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 223, 855, 855, 855, 855, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_8_7_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r suffix2582 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r ([8819009065798562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_8_7_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l suffix2583 = some suffix2616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2616
  | decide +kernel

theorem ok_root_8_7_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r suffix2616 = some suffix2649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 21, 511, 915, 511, 21, 511, 511, 511, 855, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2649
  | decide +kernel

theorem ok_root_8_7_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l suffix2649 = some suffix2650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l ([7932059403660622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2650
  | decide +kernel

theorem ok_root_8_7_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r suffix2650 = some suffix2651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2651
  | decide +kernel

theorem ok_root_8_7_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l suffix2651 = some suffix2652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l ([7752082716708286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2652
  | decide +kernel

theorem ok_root_8_7_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r suffix2652 = some suffix2653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2653
  | decide +kernel

theorem ok_root_8_7_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l suffix2653 = some suffix2654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l ([8107569617575574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2654
  | decide +kernel

theorem ok_root_8_7_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r suffix2654 = some suffix2654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2654
  | decide +kernel

theorem ok_root_8_7_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l suffix2654 = some suffix2655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l ([7769443619618622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2655
  | decide +kernel

theorem ok_root_8_7_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r suffix2655 = some suffix2656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r ([8054929811377558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2656
  | decide +kernel

theorem ok_root_8_7_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l suffix2656 = some suffix2657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l ([8037663640579198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2657
  | decide +kernel

theorem ok_root_8_7_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r suffix2657 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_8_7_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l suffix2658 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l ([7884058044435694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_8_7_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r suffix2659 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_8_7_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l suffix2660 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l ([8248332356365614] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_8_7_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r suffix2661 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r ([8309690100231310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_8_7_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l suffix2662 = some suffix2695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix2695
  | decide +kernel

theorem ok_root_8_7_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r suffix2695 = some suffix2696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r ([8134137263099110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2696
  | decide +kernel

theorem ok_root_8_7_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_7.r T5_9.l suffix2348 = some suffix2696 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.r T4_7.r T5_9.l suffix2349 = some suffix2696
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
            · exact ok_root_8_7_9_b14_b0
            · exact ok_root_8_7_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
            · exact ok_root_8_7_9_b14_b2
            · exact ok_root_8_7_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2446)
            · exact ok_root_8_7_9_b14_b4
            · exact ok_root_8_7_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2480)
            · exact ok_root_8_7_9_b14_b6
            · exact ok_root_8_7_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
            · exact ok_root_8_7_9_b14_b8
            · exact ok_root_8_7_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
            · exact ok_root_8_7_9_b14_b10
            · exact ok_root_8_7_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
            · exact ok_root_8_7_9_b14_b12
            · exact ok_root_8_7_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
            · exact ok_root_8_7_9_b14_b14
            · exact ok_root_8_7_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
            · exact ok_root_8_7_9_b14_b16
            · exact ok_root_8_7_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2652)
            · exact ok_root_8_7_9_b14_b18
            · exact ok_root_8_7_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2654)
            · exact ok_root_8_7_9_b14_b20
            · exact ok_root_8_7_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2655)
            · exact ok_root_8_7_9_b14_b22
            · exact ok_root_8_7_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
            · exact ok_root_8_7_9_b14_b24
            · exact ok_root_8_7_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
            · exact ok_root_8_7_9_b14_b26
            · exact ok_root_8_7_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_8_7_9_b14_b28
            · exact ok_root_8_7_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2695)
            · exact ok_root_8_7_9_b14_b30
            · exact ok_root_8_7_9_b14_b31

theorem ok_root_8_7_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_7.r T5_9.r suffix2696 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_7.r T5_9.r ([8045807167466518] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_9.l suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_9.r suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_9.l suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_9.r suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_9.l suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_9.r suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_9.l suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_9.r suffix2697 = some suffix2697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2697
  | decide +kernel

theorem ok_root_8_7_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_9.l suffix2697 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_7_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_9.r suffix2698 = some suffix2698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2698
  | decide +kernel

theorem ok_root_8_7_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_9.l suffix2698 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_8_7_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_9.r suffix2699 = some suffix2699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2699
  | decide +kernel

theorem ok_root_8_7_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_9.l suffix2699 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_9.l ([7888259687869322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_8_7_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_9.r suffix2700 = some suffix2700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2700
  | decide +kernel

theorem ok_root_8_7_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_9.l suffix2700 = some suffix2701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_9.l ([7848822878866486] ++ tail) = some tail from by
      intro tail
      rfl) suffix2701
  | decide +kernel

theorem ok_root_8_7_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_9.r suffix2701 = some suffix2702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2702
  | decide +kernel

theorem ok_root_8_7_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_7.v).add T5_9.v) T1_5 T2_11 T3_8 T4_7 T5_9 suffix2129 = some suffix2702 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_11 T3_8 T4_7 T5_9 suffix2130 = some suffix2702
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
            · exact ok_root_8_7_9_b0
            · exact ok_root_8_7_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_8_7_9_b2
            · exact ok_root_8_7_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
            · exact ok_root_8_7_9_b4
            · exact ok_root_8_7_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_8_7_9_b6
            · exact ok_root_8_7_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_8_7_9_b8
            · exact ok_root_8_7_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
            · exact ok_root_8_7_9_b10
            · exact ok_root_8_7_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_8_7_9_b12
            · exact ok_root_8_7_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_8_7_9_b14
            · exact ok_root_8_7_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b16
            · exact ok_root_8_7_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b18
            · exact ok_root_8_7_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b20
            · exact ok_root_8_7_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b22
            · exact ok_root_8_7_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_7_9_b24
            · exact ok_root_8_7_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
            · exact ok_root_8_7_9_b26
            · exact ok_root_8_7_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
            · exact ok_root_8_7_9_b28
            · exact ok_root_8_7_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
            · exact ok_root_8_7_9_b30
            · exact ok_root_8_7_9_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
