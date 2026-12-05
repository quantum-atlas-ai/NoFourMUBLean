import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_05.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.r T4_5.l T5_10.r suffix1940 = some suffix1941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.r T4_5.l T5_10.r ([3691232053984957818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1941
  | decide +kernel

theorem ok_root_8_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_8.r T4_5.r T5_10.l suffix1941 = some suffix1979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_8.r T4_5.r T5_10.l ([0, 2163860869624752562, 2596971238460811050, 1281638474724117194, 9, 13, 2471081976033494626, 664927247427570362, 1615608422922037250, 2441637090212977822, 2920184132179986810, 996298173769134078, 1893925619417385722, 2234942098590391226, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 1171, 287, 1171, 287, 600478480749833942, 1461826801060735714, 9, 3073500033925601570, 1739968351218879814, 2245259768204978858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1979
  | decide +kernel

theorem ok_root_8_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.r T4_5.r T5_10.r suffix1979 = some suffix1991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_8.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_8.r T4_5.r T5_10.r ([0, 2822718447570183362, 9, 3182439138479031954, 9, 2408048000910985242, 3218670657953998250, 3327200650413564946, 2219081796507756450, 2615692910710171130, 3425572452553209578, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1991
  | decide +kernel

theorem ok_root_8_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_8.v).add T4_5.v).add T5_10.v) T1_7 T2_5 T3_8 T4_5 T5_10 suffix371 = some suffix1991 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_5 T3_8 T4_5 T5_10 suffix372 = some suffix1991
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix376)
            · exact ok_root_8_5_10_b0
            · exact ok_root_8_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
            · exact ok_root_8_5_10_b2
            · exact ok_root_8_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_8_5_10_b4
            · exact ok_root_8_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_8_5_10_b6
            · exact ok_root_8_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
            · exact ok_root_8_5_10_b8
            · exact ok_root_8_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
            · exact ok_root_8_5_10_b10
            · exact ok_root_8_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
            · exact ok_root_8_5_10_b12
            · exact ok_root_8_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
            · exact ok_root_8_5_10_b14
            · exact ok_root_8_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_8_5_10_b16
            · exact ok_root_8_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_8_5_10_b18
            · exact ok_root_8_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
            · exact ok_root_8_5_10_b20
            · exact ok_root_8_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
            · exact ok_root_8_5_10_b22
            · exact ok_root_8_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
            · exact ok_root_8_5_10_b24
            · exact ok_root_8_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_5_10_b26
            · exact ok_root_8_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
            · exact ok_root_8_5_10_b28
            · exact ok_root_8_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
            · exact ok_root_8_5_10_b30
            · exact ok_root_8_5_10_b31

theorem ok_root_8_5_11 : run_root_8_5 T5_11 suffix1991 = some suffix1996 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_11 ([0, 3038691844418348458, 3272686002068004870, 2985145937383461470, 2876457263061723018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1996
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix303 = some suffix1996 := by
  have h12 : allH [] run_root_8_5 suffix1996 = some suffix1996 := rfl
  have h11 := prepend (f := run_root_8_5) ok_root_8_5_11 h12
  have h10 := prepend (f := run_root_8_5) ok_root_8_5_10 h11
  have h9 := prepend (f := run_root_8_5) ok_root_8_5_9 h10
  have h8 := prepend (f := run_root_8_5) ok_root_8_5_8 h9
  have h7 := prepend (f := run_root_8_5) ok_root_8_5_7 h8
  have h6 := prepend (f := run_root_8_5) ok_root_8_5_6 h7
  have h5 := prepend (f := run_root_8_5) ok_root_8_5_5 h6
  have h4 := prepend (f := run_root_8_5) ok_root_8_5_4 h5
  have h3 := prepend (f := run_root_8_5) ok_root_8_5_3 h4
  have h2 := prepend (f := run_root_8_5) ok_root_8_5_2 h3
  have h1 := prepend (f := run_root_8_5) ok_root_8_5_1 h2
  have h0 := prepend (f := run_root_8_5) ok_root_8_5_0 h1
  exact h0

theorem ok_root_8_6 : run_root_8 T4_6 suffix1996 = some suffix2037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([6195900630338638, 0, 5399750026583758, 6371457083640810, 941841115067195390, 5985196887789254, 0, 934402897263156574, 0, 9, 0, 6827694229929022, 7531140558371634, 7504967396457058, 8319532208298314, 6696224660168094, 7672503992081558, 6898603879603270, 7619839824100170, 0, 494759737485687042, 17431099932145826, 837666687791658530, 1174628063170148674, 9, 494918917001173250, 1544345505209005770, 1992740236939619390, 9, 0, 33507539730694142, 1133273919020477394, 6811346556186102, 476021335775947782, 1462037237278690130, 0, 9, 1498703171221694738, 9, 0, 2264349605052188682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2037
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix2037 = some suffix2037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2037
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2037 = some suffix2037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2037
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix2037 = some suffix2037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2037
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix2037 = some suffix2038 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([6653314077706706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2038
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix2038 = some suffix2041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([445674834641747974, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2041
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix290 = some suffix2041 := by
  have h12 : allH [] run_root_8 suffix2041 = some suffix2041 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_5.v).add T3_9.v).add v.v) T1_7 T2_5 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix2041 = some suffix2050 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([0, 0, 6029376595420610, 698066513507243906, 131114560763062818, 0, 17, 1900526866044209978, 3841578544261322314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2050
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix2050 = some suffix2050 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2050
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix2050 = some suffix2051 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2051
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix2051 = some suffix2052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([3610692698282922126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2052
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix2052 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

noncomputable def run_root_9_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_9.v).add T4_5.v).add v.v) T1_7 T2_5 T3_9 T4_5 v

theorem ok_root_9_5_0 : run_root_9_5 T5_0 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_1 : run_root_9_5 T5_1 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_2 : run_root_9_5 T5_2 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_3 : run_root_9_5 T5_3 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_4 : run_root_9_5 T5_4 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_5 : run_root_9_5 T5_5 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_6 : run_root_9_5 T5_6 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_7 : run_root_9_5 T5_7 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_8 : run_root_9_5 T5_8 suffix2054 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_5_9 : run_root_9_5 T5_9 suffix2054 = some suffix2058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_9 ([0, 348039409147808290, 6398210870651578, 69317608655228350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2058
  | decide +kernel

theorem ok_root_9_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.l T4_5.l T5_10.l suffix2059 = some suffix2059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.l T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2059
  | decide +kernel

theorem ok_root_9_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.l T4_5.l T5_10.r suffix2059 = some suffix2059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.l T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2059
  | decide +kernel

theorem ok_root_9_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.l T4_5.r T5_10.l suffix2059 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.l T4_5.r T5_10.l ([7454084809148090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_9_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.l T4_5.r T5_10.r suffix2060 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.l T4_5.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_9_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.r T4_5.l T5_10.l suffix2060 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.r T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_9_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.r T4_5.l T5_10.r suffix2060 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_9_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.r T4_5.r T5_10.l suffix2060 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.l T3_9.r T4_5.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_9_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.r T4_5.r T5_10.r suffix2060 = some suffix2060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.l T3_9.r T4_5.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2060
  | decide +kernel

theorem ok_root_9_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.l T4_5.l T5_10.l suffix2060 = some suffix2105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.l T4_5.l T5_10.l ([0, 1006901959893918938, 1841039789921583110, 3591501953676824894, 605413091677705622, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 1867388556512829782, 13, 2541310019367074090, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 3019905440378197146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2105
  | decide +kernel

theorem ok_root_9_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.l T4_5.l T5_10.r suffix2105 = some suffix2141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.l T4_5.l T5_10.r ([0, 2543697212633030662, 3529286319678472198, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 3011991915364278278, 1206018852670029830, 1, 4411887160731447422, 3673622276811215142, 3674056996053975046, 3601758197159268438, 3529897716233822214] ++ tail) = some tail from by
      intro tail
      rfl) suffix2141
  | decide +kernel

theorem ok_root_9_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.l T4_5.r T5_10.l suffix2141 = some suffix2292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.l T4_5.r T5_10.l ([0, 7339383571974050, 8584493698249406, 8029227915286266, 0, 287, 287, 287, 287, 287, 287, 287, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 21, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 0, 1291, 1291, 287, 1171, 287, 21, 619794701400115178, 1381743064617460786, 21, 8469963521291986, 0, 287, 287, 287, 1171, 287, 287, 1171, 287, 287, 287, 1171, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 6679414761294810, 0, 287, 287, 1171, 287, 287, 287, 1171, 287, 287, 1171, 287, 287, 287, 287, 287, 287, 1171, 287, 1171, 287, 1171, 287, 287, 1171, 287, 287, 287, 1171, 287, 600971063464053362, 0, 287, 1171, 287, 287, 1171, 287, 21, 7647152161974482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2292
  | decide +kernel

theorem ok_root_9_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.l T4_5.r T5_10.r suffix2292 = some suffix2458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.l T4_5.r T5_10.r ([0, 1382542555726696454, 288228839064916878, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 2274034654190149638, 0, 287, 287, 1171, 287, 287, 287, 1171, 567054577761777090, 287, 287, 1171, 458933036793198010, 287, 287, 287, 287, 287, 287, 1171, 1171, 287, 283, 287, 287, 287, 287, 287, 287, 1238487673480000166, 0, 287, 1986050353970352134, 1291, 1291, 287, 287, 287, 287, 1814948906978500806, 2111781948487368710, 8451071306904874, 945753809768452622, 2210994424629231926, 1166193808257348698, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 3021747481301049350, 0, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 287, 1913975639152419638, 0, 287, 287, 287, 287, 287, 2283324406012870710, 2589551176162967558, 287, 287, 287, 287, 3300522796564541734, 287, 2823430682735181830, 18013949229913306, 1634805350910444134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2458
  | decide +kernel

theorem ok_root_9_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.r T4_5.l T5_10.l suffix2458 = some suffix2458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.r T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2458
  | decide +kernel

theorem ok_root_9_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.r T4_5.l T5_10.r suffix2458 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.r T4_5.l T5_10.r ([2570248109151469574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_9_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.r T4_5.r T5_10.l suffix2459 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.l T2_5.r T3_9.r T4_5.r T5_10.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_9_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.r T4_5.r T5_10.r suffix2460 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.l T2_5.r T3_9.r T4_5.r T5_10.r ([0, 2111889155072114758, 117092856944542670, 1463668642824200630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.l T4_5.l T5_10.l suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.l T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.l T4_5.l T5_10.r suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.l T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.l T4_5.r T5_10.l suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.l T4_5.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.l T4_5.r T5_10.r suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.l T4_5.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.r T4_5.l T5_10.l suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.r T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.r T4_5.l T5_10.r suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.r T4_5.r T5_10.l suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.l T3_9.r T4_5.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.r T4_5.r T5_10.r suffix2464 = some suffix2464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.l T3_9.r T4_5.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2464
  | decide +kernel

theorem ok_root_9_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.l T4_5.l T5_10.l suffix2464 = some suffix2466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.l T4_5.l T5_10.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2466
  | decide +kernel

theorem ok_root_9_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.l T4_5.l T5_10.r suffix2466 = some suffix2467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.l T4_5.l T5_10.r ([3556563870967501694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2467
  | decide +kernel

theorem ok_root_9_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.l T4_5.r T5_10.l suffix2467 = some suffix2481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.l T4_5.r T5_10.l ([0, 13, 1152032742735882090, 2064218729365363434, 2569387147119974434, 285692700220984726, 1016234613126359642, 2461538250884806514, 87938937264548974, 782240947086190962, 13, 1533163408576101470, 2038261457519389218, 1885306196408924538] ++ tail) = some tail from by
      intro tail
      rfl) suffix2481
  | decide +kernel

theorem ok_root_9_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.l T4_5.r T5_10.r suffix2481 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.l T4_5.r T5_10.r ([0, 1940320551933625762, 3101682715641894146, 3444558492882731686, 1940144879180867306, 2507835462884877578, 2984685882789459042, 3530391095178334478, 1553293266417984978, 2364081258220135358, 3335544440898459250, 2525256803719391162, 2813737413256029754, 2408352673180866338, 2813966472451532114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_9_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.r T4_5.l T5_10.l suffix2496 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.r T4_5.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_9_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.r T4_5.l T5_10.r suffix2496 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.r T4_5.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_9_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.r T4_5.r T5_10.l suffix2496 = some suffix2497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.l.v) T1_7.r T2_5.r T3_9.r T4_5.r T5_10.l ([512156911865748082] ++ tail) = some tail from by
      intro tail
      rfl) suffix2497
  | decide +kernel

theorem ok_root_9_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.r T4_5.r T5_10.r suffix2497 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_10.r.v) T1_7.r T2_5.r T3_9.r T4_5.r T5_10.r ([0, 1418229258648880402, 2229281442093490766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_9_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_9.v).add T4_5.v).add T5_10.v) T1_7 T2_5 T3_9 T4_5 T5_10 suffix2058 = some suffix2500 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_5 T3_9 T4_5 T5_10 suffix2059 = some suffix2500
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
            · exact ok_root_9_5_10_b0
            · exact ok_root_9_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_5_10_b2
            · exact ok_root_9_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_5_10_b4
            · exact ok_root_9_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_5_10_b6
            · exact ok_root_9_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_9_5_10_b8
            · exact ok_root_9_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_9_5_10_b10
            · exact ok_root_9_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2458)
            · exact ok_root_9_5_10_b12
            · exact ok_root_9_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_9_5_10_b14
            · exact ok_root_9_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b16
            · exact ok_root_9_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b18
            · exact ok_root_9_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b20
            · exact ok_root_9_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_9_5_10_b22
            · exact ok_root_9_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
            · exact ok_root_9_5_10_b24
            · exact ok_root_9_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
            · exact ok_root_9_5_10_b26
            · exact ok_root_9_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_9_5_10_b28
            · exact ok_root_9_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
            · exact ok_root_9_5_10_b30
            · exact ok_root_9_5_10_b31

theorem ok_root_9_5_11 : run_root_9_5 T5_11 suffix2500 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_11 ([0, 3056478027562303494, 2552923725606215686, 2192424684478693382, 2931015515362936058] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix2054 = some suffix2505 := by
  have h12 : allH [] run_root_9_5 suffix2505 = some suffix2505 := rfl
  have h11 := prepend (f := run_root_9_5) ok_root_9_5_11 h12
  have h10 := prepend (f := run_root_9_5) ok_root_9_5_10 h11
  have h9 := prepend (f := run_root_9_5) ok_root_9_5_9 h10
  have h8 := prepend (f := run_root_9_5) ok_root_9_5_8 h9
  have h7 := prepend (f := run_root_9_5) ok_root_9_5_7 h8
  have h6 := prepend (f := run_root_9_5) ok_root_9_5_6 h7
  have h5 := prepend (f := run_root_9_5) ok_root_9_5_5 h6
  have h4 := prepend (f := run_root_9_5) ok_root_9_5_4 h5
  have h3 := prepend (f := run_root_9_5) ok_root_9_5_3 h4
  have h2 := prepend (f := run_root_9_5) ok_root_9_5_2 h3
  have h1 := prepend (f := run_root_9_5) ok_root_9_5_1 h2
  have h0 := prepend (f := run_root_9_5) ok_root_9_5_0 h1
  exact h0

theorem ok_root_9_6 : run_root_9 T4_6 suffix2505 = some suffix2544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 6679659582491686, 0, 0, 21, 7575928568928866, 21, 0, 8177833918232634, 396314053569410474, 21, 8574267012233354, 999797090067920378, 8319249667094530, 612487625637819762, 21, 0, 21, 0, 7022393149672574, 7787845597834122, 7752606003284610, 935371571300715402, 197173216922053562, 0, 972072534997223634, 1796336570814080746, 179658353150409290, 197902356315965546, 1400354278478644770, 1759824508369373434, 1372796784759220410, 2039408316490254082, 7453655605086914, 8399543856966130, 0, 1283435948603184562, 2183197503663704234, 1337383370654639882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2544
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix2544 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([8582109660265434] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix2545 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix2545 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 0, 8012420898600898, 854543782894426290, 7479841602406554, 7576748173777346, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix2552 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 7603300605146666, 21, 7075424017139426, 0, 7181019445909338, 0, 7647537824921434, 7366200681567698, 7409846243800978, 7436303036872666, 7216452724938346, 7181345502934690, 7409889088690058, 0, 7691603870685114, 7331101974025770, 7313621163636378, 7445167606159410, 7471650064201898, 7119849993500394, 7049575524775754, 9, 7418753657985002, 7427643921610850, 0, 6864892648273178, 0, 6706674534077778, 6495688426534306, 13, 6979224010848026, 6943430730061858, 6706133535439010, 6609316818794466, 6011440082483362, 0, 6943679469385562, 21, 7269065830905930, 7084399811360530, 7031691846932298, 21, 21, 21, 6899638941751250, 7269065889650682, 21, 0, 6873387942393738, 7251533585709218, 7234018465872146, 6943808091969426, 6829544614344690, 7084296388147458, 7031579770870138, 6785358351341602, 6627105868994698, 7524126284790074, 7251533636073554, 7234018499467466, 7110710445422770, 7049197718362418, 0, 6864669527873010, 6724017863448082, 13, 21, 6600743846237914, 6161205827188114, 7031700495587082, 6908469436446618, 6574407182235298, 0, 6530606820783690, 6266835615504026, 5906436873540730, 68468785966658754, 6363343782074138, 6046796069001082, 5730343356880306, 5119212552828418, 6926233127753554, 6785589952624570, 13, 6082238021826130, 6785392736245738, 6591964463380570, 6293052439566042, 5862189885372234, 620260163075393826, 0, 7374456090339506, 7401101283310034, 0, 0, 7216349368850434, 7163658437531786, 7093126933198954, 7005234496051442, 6697483479807914, 6416128628103226, 0, 1470745403731269866, 1334024260015405082, 51390799828212658, 698066460709747418, 1767358697050983058, 1087974525287410490, 410742355712589142, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2041 = some suffix2663 := by
  have h12 : allH [] run_root_9 suffix2663 = some suffix2663 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add v.v) T1_7 T2_5 T3_10 v L5

noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add T4_0.v).add v.v) T1_7 T2_5 T3_10 T4_0 v

theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix2663 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix2663 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix2663 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix2663 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix2663 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix2663 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix2663 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_10_0_7 : run_root_10_0 T5_7 suffix2663 = some suffix2664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2664
  | decide +kernel

theorem ok_root_10_0_8 : run_root_10_0 T5_8 suffix2664 = some suffix2766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_8 ([0, 3932302180304937134, 4509953295753679906, 0, 2729822423822795150, 2874333461853442918, 0, 3332988251913568262, 3404728881416970782, 1233994792622535382, 1774426197916058818, 3080575150003585758, 3161534071983498426, 1540239790164665198, 3905156631147073910, 4003707674805916582, 752356223553094654, 1486196070750709186, 3387101339510953162, 3562354352994829930, 0, 5, 0, 4608314962933641854, 4607901400440763278, 4608740851362182570, 4427985839062512818, 4535614678663681426, 4608872535218607754, 4608599744640849682, 4428782099473896930, 4608521318269376122, 4573081421144397762, 4383534644990056250, 0, 911, 83, 83, 83, 911, 911, 4544903224046073122, 4490736883215447354, 4608731595783173906, 83, 4608371106519758426, 911, 83, 4608191052942685698, 911, 83, 911, 911, 4608287724074882642, 4608146969440310882, 911, 911, 5, 4608643707850577746, 4607892312264308378, 5, 4599970734075287746, 0, 0, 4292870083883046738, 500840739235153442, 1076368959682971522, 1717591092871907498, 0, 911, 911, 911, 911, 911, 911, 911, 911, 4607733810984384050, 911, 911, 911, 911, 1987648739963063246, 5, 0, 4320862610254731426, 5, 0, 911, 911, 911, 911, 911, 911, 911, 911, 5, 911, 911, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2766
  | decide +kernel

theorem ok_root_10_0_9 : run_root_10_0 T5_9 suffix2766 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_9 ([0, 0, 3940656900082763938, 4608325414615286642, 4607549838271539338, 0, 3323663804295914530, 17, 3152526674858411546, 2017620731963975042, 3778527297780811226, 3670440683071317818, 17, 0, 17, 83, 83, 17, 3886727265783350482, 17, 17, 2909332690352358482, 17, 911, 4400084666356393354, 17, 17, 911, 4319019727034869306, 17, 17, 17, 0, 0, 4607496668417393794, 4580167112782546298, 4608459281862891058, 21, 4607205959495841386, 4309950808731256674, 4608313781398402962, 4608041016573655066, 4608164964724111170, 4607848219350431762, 4608855028344789042, 4608617439264463034, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4445577758819423570, 17, 83, 83, 83, 83, 83, 83, 4608041510813414930, 83, 83, 83, 83, 83, 911, 83, 4607997418721105514, 4607839080498812538, 83, 83, 4608538128998143834, 83, 4607592737792612714, 4607478818549626682, 17, 4608722747806439730, 4608476371235617202, 4608344846812624906, 4608041312875747450, 0, 4607663406727559394, 21, 4607381554099911202, 21, 0, 4607224828398955630, 4041448498930013834, 4607989573623651350, 0, 4607391784321267938, 4490095634393479722, 1909534100212377818, 0, 3188555789880796522, 3179548478797620746, 911, 3593881295988067142, 911, 17, 911, 911, 4589552278126073434, 17, 911, 3292593119509765254, 2364781227988823438, 3643418776433854722, 911, 3175046341584039666, 4066756866029464346, 4147821883444467770, 4410398512886324002, 2558937389003447646, 4607742682503380390, 3931649271272000654, 0, 4608740988033235298, 4608459426981345818, 4474098908615678370, 4608986857596926522, 0, 911, 83, 4608415232778712890, 4608287672266897226, 83, 83, 5, 83, 911, 911, 4608371140686411650, 4608243580182984602, 911, 83, 4608801955719182378, 4608705172942993466, 911, 4609021848989161842, 911, 4609294381759994274, 911, 911, 4608687722448795754, 4608582143571204226, 911, 911, 5, 4608942624286669034, 4607203448386526206, 4608085611092547818, 4607742503268333938, 4519029038416665178, 4608872203637938914, 4554688661869828434, 4608441491831077306, 4338991220056398458, 4608934364020030322, 4347874982169156386, 4608775716794883094, 4608270199756561026, 5, 4528141747443735450, 4527737380995603074, 0, 4608270224872577746, 21, 4608049979268414378, 17, 4608696195760946018, 21, 4608582133811125414, 4609039294567472182, 4319653508434369258, 4318958565303491490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_10_0_10 : run_root_10_0 T5_10 suffix2947 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_10 ([0, 21, 4418037292662999874, 4607549150573309302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_10_0_11 : run_root_10_0 T5_11 suffix2951 = some suffix2952 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_11 ([4608768060611315714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2952
  | decide +kernel

theorem ok_root_10_0 : run_root_10 T4_0 suffix2663 = some suffix2952 := by
  have h12 : allH [] run_root_10_0 suffix2952 = some suffix2952 := rfl
  have h11 := prepend (f := run_root_10_0) ok_root_10_0_11 h12
  have h10 := prepend (f := run_root_10_0) ok_root_10_0_10 h11
  have h9 := prepend (f := run_root_10_0) ok_root_10_0_9 h10
  have h8 := prepend (f := run_root_10_0) ok_root_10_0_8 h9
  have h7 := prepend (f := run_root_10_0) ok_root_10_0_7 h8
  have h6 := prepend (f := run_root_10_0) ok_root_10_0_6 h7
  have h5 := prepend (f := run_root_10_0) ok_root_10_0_5 h6
  have h4 := prepend (f := run_root_10_0) ok_root_10_0_4 h5
  have h3 := prepend (f := run_root_10_0) ok_root_10_0_3 h4
  have h2 := prepend (f := run_root_10_0) ok_root_10_0_2 h3
  have h1 := prepend (f := run_root_10_0) ok_root_10_0_1 h2
  have h0 := prepend (f := run_root_10_0) ok_root_10_0_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
