import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_10.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_2.r T4_1.r T5_8.r suffix2052 = some suffix2069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_2.r T4_1.r T5_8.r ([0, 1603289575393248866, 17, 1783433715123684634, 2558052318488372914, 662037631070906250, 1954569921092307170, 1387116638694639082, 17, 851189090210334234, 2022124383347775842, 1549246414275380322, 2386915365178557986, 346785897409022026, 17, 527070688560736082, 1630311215716870250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2069
  | decide +kernel

theorem ok_root_2_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add T4_1.v).add T5_8.v) T1_8 T2_10 T3_2 T4_1 T5_8 suffix130 = some suffix2069 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_2 T4_1 T5_8 suffix131 = some suffix2069
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix154)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix151)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
            · exact ok_root_2_1_8_b0
            · exact ok_root_2_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix142)
            · exact ok_root_2_1_8_b2
            · exact ok_root_2_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_1_8_b4
            · exact ok_root_2_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
            · exact ok_root_2_1_8_b6
            · exact ok_root_2_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix152)
            · exact ok_root_2_1_8_b8
            · exact ok_root_2_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
            · exact ok_root_2_1_8_b10
            · exact ok_root_2_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
            · exact ok_root_2_1_8_b12
            · exact ok_root_2_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix154)
            · exact ok_root_2_1_8_b14
            · exact ok_root_2_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix355)
            · exact ok_root_2_1_8_b16
            · exact ok_root_2_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_2_1_8_b18
            · exact ok_root_2_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
            · exact ok_root_2_1_8_b20
            · exact ok_root_2_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_2_1_8_b22
            · exact ok_root_2_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
            · exact ok_root_2_1_8_b24
            · exact ok_root_2_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1993)
            · exact ok_root_2_1_8_b26
            · exact ok_root_2_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_2_1_8_b28
            · exact ok_root_2_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2052)
            · exact ok_root_2_1_8_b30
            · exact ok_root_2_1_8_b31

theorem ok_root_2_1_9 : run_root_2_1 T5_9 suffix2069 = some suffix2100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_9 ([0, 3189541106299706026, 2730314003506011406, 3035432337632312398, 0, 3878037386671692170, 3861319208801409850, 3852426659193952898, 3262305977835199694, 3590272584681266230, 5, 3680573524474338122, 0, 4427967533693278746, 4401170665487472890, 4472652030062245538, 3814555253656214114, 3517317695346665498, 4165836316606642538, 3760512289998046970, 1792440433306738126, 0, 2891318291413269710, 2955468342858620318, 3215577739285404790, 2368901331148729226, 0, 2837274855493388778, 3053447826526865738, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2100
  | decide +kernel

theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix2100 = some suffix2100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2100
  | decide +kernel

theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix2100 = some suffix2100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2100
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix115 = some suffix2100 := by
  have h12 : allH [] run_root_2_1 suffix2100 = some suffix2100 := rfl
  have h11 := prepend (f := run_root_2_1) ok_root_2_1_11 h12
  have h10 := prepend (f := run_root_2_1) ok_root_2_1_10 h11
  have h9 := prepend (f := run_root_2_1) ok_root_2_1_9 h10
  have h8 := prepend (f := run_root_2_1) ok_root_2_1_8 h9
  have h7 := prepend (f := run_root_2_1) ok_root_2_1_7 h8
  have h6 := prepend (f := run_root_2_1) ok_root_2_1_6 h7
  have h5 := prepend (f := run_root_2_1) ok_root_2_1_5 h6
  have h4 := prepend (f := run_root_2_1) ok_root_2_1_4 h5
  have h3 := prepend (f := run_root_2_1) ok_root_2_1_3 h4
  have h2 := prepend (f := run_root_2_1) ok_root_2_1_2 h3
  have h1 := prepend (f := run_root_2_1) ok_root_2_1_1 h2
  have h0 := prepend (f := run_root_2_1) ok_root_2_1_0 h1
  exact h0

theorem ok_root_2_2 : run_root_2 T4_2 suffix2100 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 0, 2467978947559294898, 2217102021921722374, 3107490592979485566, 2296843200392365962, 0, 3422742171430479882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix2108 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix2108 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix2108 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix2108 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix2108 = some suffix2110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([2021058728637636614, 8618078454497694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2110
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix2110 = some suffix2110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2110
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix2110 = some suffix2111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([2191866235858197114] ++ tail) = some tail from by
      intro tail
      rfl) suffix2111
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix2111 = some suffix2117 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 2776358280232967114, 0, 2578736732543392754, 2587919681960549258, 1768643004718914998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2117
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix2117 = some suffix2128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 3360766817235639918, 0, 3181673972874198390, 3217280067802885278, 3451792936650415110, 3209064972185345342, 3298872799422061506, 0, 7083907029379762, 1443776816350240030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2128
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix52 = some suffix2128 := by
  have h12 : allH [] run_root_2 suffix2128 = some suffix2128 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_3.v).add v.v) T1_8 T2_10 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix2128 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0, 0, 1551916678118424566, 1803097911286947678, 0, 2802904931856555382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_3.v).add T4_1.v).add v.v) T1_8 T2_10 T3_3 T4_1 v

theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_3_1_5 : run_root_3_1 T5_5 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix2135 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix2135 = some suffix2136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2136
  | decide +kernel

theorem ok_root_3_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.l T4_1.l T5_8.l suffix2137 = some suffix2137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2137
  | decide +kernel

theorem ok_root_3_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.l T4_1.l T5_8.r suffix2137 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.l T4_1.l T5_8.r ([3396830594603161346] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.l T4_1.r T5_8.l suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.l T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.l T4_1.r T5_8.r suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.r T4_1.l T5_8.l suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.r T4_1.l T5_8.r suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.r T4_1.r T5_8.l suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.r T4_1.r T5_8.r suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.r T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.l T4_1.l T5_8.l suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.l T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.l T4_1.l T5_8.r suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.l T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.l T4_1.r T5_8.l suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.l T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.l T4_1.r T5_8.r suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.r T4_1.l T5_8.l suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.r T4_1.l T5_8.r suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.r T4_1.r T5_8.l suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.r T4_1.r T5_8.r suffix2138 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.r T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_3_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.l T4_1.l T5_8.l suffix2138 = some suffix2176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.l T4_1.l T5_8.l ([0, 2631311412363452422, 0, 95, 95, 95, 95, 709629200242462910, 0, 95, 95, 95, 95, 95, 734957551291551862, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 2776658283893006582, 439254891997923698, 0, 1139, 95, 1139, 95, 95, 1139] ++ tail) = some tail from by
      intro tail
      rfl) suffix2176
  | decide +kernel

theorem ok_root_3_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.l T4_1.l T5_8.r suffix2176 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.l T4_1.l T5_8.r ([0, 3388425549343889362, 4121408912836530758, 4031911934193309418, 2441927362699884594, 5, 2657326089521849350, 3814557009953502922, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 5, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3969750721124898074, 3915627437534222386, 0, 1139, 1139, 1139, 1139, 95, 95, 95, 1139, 1139, 1139, 3019288524085009462, 0, 95, 95, 95, 95, 1139, 95, 1139, 1139, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 95, 95, 95, 1139, 95, 0, 1139, 5, 95, 4607831014549689850, 1139, 1139, 1139, 1139, 4328414821578970994, 1139, 1139, 1139, 1139, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 1139, 95, 1139, 1139, 1139, 95, 1139, 3262570916290239330, 0, 95, 95, 3698663930407688362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_3_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.l T4_1.r T5_8.l suffix2318 = some suffix2357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.l T4_1.r T5_8.l ([0, 2739414596818550790, 1704387212171280390, 0, 1, 95, 1, 1387855871286276102, 95, 2315420923293671430, 95, 95, 1, 95, 95, 95, 95, 95, 95, 1387917289318690822, 95, 951279652213198854, 95, 95, 2640616454657490950, 2812167055802015750, 0, 1225348362047762438, 1702747102577397766, 122679107757453862, 95, 527528051479629830, 1148866221517107206, 95, 1369692007923355654, 1139, 545454523322020118, 1847433847343534086, 1766796222274617350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2357
  | decide +kernel

theorem ok_root_3_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.l T4_1.r T5_8.r suffix2357 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.l T4_1.r T5_8.r ([0, 3761023627447050246, 4454427951249101646, 2810254482173051246, 3526326221620290658, 0, 95, 95, 95, 95, 95, 95, 1, 95, 95, 95, 347, 95, 95, 95, 2999923815815135238, 3607839053386145966, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 0, 95, 95, 95, 95, 95, 4608068199840691482, 347, 4373670050550150118, 95, 4608121096599172290, 4067320169449710110, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 3441751215948447750, 4319574447831007742, 3996129956052664326, 4608478153831199742, 3482666336744546310, 4607963505768779798, 0, 1139, 95, 2315016517955952646, 347, 1139, 1139, 2405246771357540358, 1139, 1139, 1139, 1702369068305305630, 1139, 1139, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 95, 347, 347, 1139, 95, 1139, 1139, 0, 1139, 4301375254058267762, 347, 4004058608304382862, 1139, 1139, 1139, 4058128269421282070, 1139, 1139, 1139, 3616441563642159926, 1139, 1139, 1139, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 347, 347, 95, 1139, 1139, 1139, 2639275699624067078, 3463275513439314686, 0, 95, 95, 1139, 95, 1139, 1139, 4264917084351722318, 2892075275198554118, 3877607001346900158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_3_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.r T4_1.l T5_8.l suffix2505 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_3_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.r T4_1.l T5_8.r suffix2505 = some suffix2506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.r T4_1.l T5_8.r ([3708691604505106306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2506
  | decide +kernel

theorem ok_root_3_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.r T4_1.r T5_8.l suffix2506 = some suffix2506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2506
  | decide +kernel

theorem ok_root_3_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.r T4_1.r T5_8.r suffix2506 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.r T4_1.r T5_8.r ([4167583761217675270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_3_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.l T4_1.l T5_8.l suffix2507 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.l T4_1.l T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_3_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.l T4_1.l T5_8.r suffix2508 = some suffix2521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.l T4_1.l T5_8.r ([0, 2756211225901811578, 771826373346790226, 2045724943634980358, 0, 1139, 1139, 1139, 1139, 2224936543885146714, 2684611568830609722, 1288979468774673598, 1441380577241279026] ++ tail) = some tail from by
      intro tail
      rfl) suffix2521
  | decide +kernel

theorem ok_root_3_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.l T4_1.r T5_8.l suffix2521 = some suffix2522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.l T4_1.r T5_8.l ([924231880657744446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2522
  | decide +kernel

theorem ok_root_3_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.l T4_1.r T5_8.r suffix2522 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.l T4_1.r T5_8.r ([0, 1261280573241656506, 2440959148840199866, 1774426619007419006, 2594081132729550034, 1702888423228539774, 2801247402409444706, 2864297325136864070, 1792440982598551442, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_3_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.r T4_1.l T5_8.l suffix2532 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.r T4_1.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_3_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.r T4_1.l T5_8.r suffix2532 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.r T4_1.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_3_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.r T4_1.r T5_8.l suffix2532 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.r T4_1.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_3_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.r T4_1.r T5_8.r suffix2532 = some suffix2533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.r T4_1.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2533
  | decide +kernel

theorem ok_root_3_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_3.v).add T4_1.v).add T5_8.v) T1_8 T2_10 T3_3 T4_1 T5_8 suffix2136 = some suffix2533 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_3 T4_1 T5_8 suffix2137 = some suffix2533
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_3_1_8_b0
            · exact ok_root_3_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b2
            · exact ok_root_3_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b4
            · exact ok_root_3_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b6
            · exact ok_root_3_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b8
            · exact ok_root_3_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b10
            · exact ok_root_3_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b12
            · exact ok_root_3_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b14
            · exact ok_root_3_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2176)
            · exact ok_root_3_1_8_b16
            · exact ok_root_3_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2357)
            · exact ok_root_3_1_8_b18
            · exact ok_root_3_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_3_1_8_b20
            · exact ok_root_3_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
            · exact ok_root_3_1_8_b22
            · exact ok_root_3_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_3_1_8_b24
            · exact ok_root_3_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_3_1_8_b26
            · exact ok_root_3_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_3_1_8_b28
            · exact ok_root_3_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_3_1_8_b30
            · exact ok_root_3_1_8_b31

theorem ok_root_3_1_9 : run_root_3_1 T5_9 suffix2533 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_9 ([0, 0, 5, 5, 3752802865421228666, 3816011761476180426, 0, 4374334163373791234, 4607901125612942666, 4347480000388142906, 4391201342136260666, 4039735733207983514, 4436563059812603690, 4373002414896002058, 4328996165799384706, 0, 3153780752353598678, 3490473457202764714, 3679932598995393194, 2612095925590407986, 0, 3314656828185385082, 3931649496282708434, 3179548624775956106, 3616398256538179474, 3404728803721258354, 17, 2837275683906398210, 3413735847731534578, 3680258328291712078, 3751506476486629498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix2564 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix2564 = some suffix2564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2564
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix2135 = some suffix2564 := by
  have h12 : allH [] run_root_3_1 suffix2564 = some suffix2564 := rfl
  have h11 := prepend (f := run_root_3_1) ok_root_3_1_11 h12
  have h10 := prepend (f := run_root_3_1) ok_root_3_1_10 h11
  have h9 := prepend (f := run_root_3_1) ok_root_3_1_9 h10
  have h8 := prepend (f := run_root_3_1) ok_root_3_1_8 h9
  have h7 := prepend (f := run_root_3_1) ok_root_3_1_7 h8
  have h6 := prepend (f := run_root_3_1) ok_root_3_1_6 h7
  have h5 := prepend (f := run_root_3_1) ok_root_3_1_5 h6
  have h4 := prepend (f := run_root_3_1) ok_root_3_1_4 h5
  have h3 := prepend (f := run_root_3_1) ok_root_3_1_3 h4
  have h2 := prepend (f := run_root_3_1) ok_root_3_1_2 h3
  have h1 := prepend (f := run_root_3_1) ok_root_3_1_1 h2
  have h0 := prepend (f := run_root_3_1) ok_root_3_1_0 h1
  exact h0

theorem ok_root_3_2 : run_root_3 T4_2 suffix2564 = some suffix2573 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 2713280781037993990, 3500262937915129862, 3415613744714235910, 2810253850003973226, 0, 3994699899665433834, 3062455025266624426, 3544340486017672586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2573
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix2573 = some suffix2573 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2573
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix2573 = some suffix2573 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2573
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix2573 = some suffix2573 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2573
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix2573 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 1, 0, 2515623860928258054, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix2578 = some suffix2595 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([0, 1, 1, 1, 0, 2047592659125395462, 0, 1, 1, 1, 1, 1, 0, 1913068906249953286, 1867800431671861254, 431622905225469958, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2595
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix2595 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix2596 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix2596 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix2597 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 1894162707695803782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2128 = some suffix2599 := by
  have h12 : allH [] run_root_3 suffix2599 = some suffix2599 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_4.v).add v.v) T1_8 T2_10 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix2599 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix2599 = some suffix2601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2601
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix2601 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2603 = some suffix2603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2603
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2603 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 3001168835511246854, 3404747704660689710, 2992495591203946502, 0, 0, 2640591384425136134, 2333920136800469334, 2278829777549271422, 2963376696098784914, 17, 0, 1, 2479823418671972358, 2992223045355413510, 2982784889166364678, 1, 3406509264107237382, 0, 2927769811535736838, 3689593427700994054, 0, 17, 3589376188490184586, 0, 17, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

noncomputable def run_root_4_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_4.v).add T4_7.v).add v.v) T1_8 T2_10 T3_4 T4_7 v

theorem ok_root_4_7_0 : run_root_4_7 T5_0 suffix2631 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_4_7_1 : run_root_4_7 T5_1 suffix2631 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_4_7_2 : run_root_4_7 T5_2 suffix2631 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_4_7_3 : run_root_4_7 T5_3 suffix2631 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_4_7_4 : run_root_4_7 T5_4 suffix2631 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_4 ([3136549733970427910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_4_7_5 : run_root_4_7 T5_5 suffix2632 = some suffix2641 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_7 T5_5 ([0, 2812343252606976006, 3171132269806740506, 2866623693128261638, 2641778263707238406, 3243497726446650174, 2955825901811557514, 3090410523756896630, 2892564400959988406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2641
  | decide +kernel

theorem ok_root_4_7_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.l T4_7.l T5_6.l suffix2642 = some suffix2649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.l T4_7.l T5_6.l ([0, 2020632891701706758, 1642436170817798150, 2127656153416876382, 1704124274464695086, 13, 1173209691821450466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2649
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
