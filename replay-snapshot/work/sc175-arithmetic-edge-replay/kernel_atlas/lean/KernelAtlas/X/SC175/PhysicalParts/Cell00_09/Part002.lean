import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_09.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_8_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2693 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_9.r.r T3_1.r.r T4_8.l.r T5_7.l.r ([0, 947, 947, 567, 567, 947, 21, 947, 947, 947, 947, 567, 567, 947, 947, 947, 947, 947, 567, 567, 567, 6161214467634338, 21, 6451321984513570, 567, 947, 947, 567, 567, 947, 6117173789037962, 947, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_1_8_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_7.l suffix2149 = some suffix2726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_1.r T4_8.l T5_7.l suffix2150 = some suffix2726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_1_8_7_b28_b0
            · exact ok_root_1_8_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_1_8_7_b28_b2
            · exact ok_root_1_8_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_1_8_7_b28_b4
            · exact ok_root_1_8_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
            · exact ok_root_1_8_7_b28_b6
            · exact ok_root_1_8_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_1_8_7_b28_b8
            · exact ok_root_1_8_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_1_8_7_b28_b10
            · exact ok_root_1_8_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_1_8_7_b28_b12
            · exact ok_root_1_8_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
            · exact ok_root_1_8_7_b28_b14
            · exact ok_root_1_8_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
            · exact ok_root_1_8_7_b28_b16
            · exact ok_root_1_8_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_1_8_7_b28_b18
            · exact ok_root_1_8_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_1_8_7_b28_b20
            · exact ok_root_1_8_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2534)
            · exact ok_root_1_8_7_b28_b22
            · exact ok_root_1_8_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_1_8_7_b28_b24
            · exact ok_root_1_8_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_1_8_7_b28_b26
            · exact ok_root_1_8_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_1_8_7_b28_b28
            · exact ok_root_1_8_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
            · exact ok_root_1_8_7_b28_b30
            · exact ok_root_1_8_7_b28_b31

theorem ok_root_1_8_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_7.r suffix2726 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.r T4_8.l T5_7.r ([0, 6748213423134498, 8801546659567874, 21, 21, 6263848889350154, 6114808616663482, 0, 947, 567, 947, 947, 947, 947, 947, 567, 6748658870647458, 567, 567, 947, 21, 567, 715, 6580949264587778, 567, 567, 947, 7679555375409602, 567, 947, 6757480657902362, 6415412266112938, 8370756529371078, 21, 750391818094597418, 5904398554666666, 8243523855517378, 21, 6301303944181106, 21, 0, 9, 804399318149985902, 1811306675021104154, 653311340865015902, 5426501260284726, 5567092472157362, 2937215111668269854, 715, 2144484880357737610, 887375247336861902, 947, 5294430923641994, 9, 9, 9, 329096534438178950, 9, 9, 715, 9, 1387239595832823886, 491006158652305566, 274930064607408686, 131367205449905978, 0, 567, 196646263056386370, 567, 567, 567, 21, 567, 567, 567, 268303295559756350, 567, 567, 567, 7319186635106430, 567, 567, 567, 567, 567, 567, 567, 5685959777252586, 567, 567, 567, 763273271123937434, 567, 567, 567, 5452897789441234, 567, 567, 7002621921819362, 6002301214455218, 6010886753285970, 0, 21, 21, 567, 21, 947, 21, 567, 567, 21, 21, 947, 21, 21, 567, 567, 567, 5923634174121314, 21, 567, 567, 21, 21, 567, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_1_8_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_7.l suffix2853 = some suffix3066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_7.l ([0, 1265509366930638598, 815149005055334554, 0, 567, 947, 567, 567, 947, 947, 567, 567, 567, 567, 567, 567, 567, 567, 567, 947, 567, 947, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 1616482349981756542, 594094968904175126, 7656059131926898, 7233619541105114, 0, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 7462777831568938, 7084219657377730, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 947, 567, 947, 567, 7568140925000194, 567, 6987754088232994, 947, 6908804293129746, 567, 567, 6873628418717290, 567, 7260441305962562, 567, 6741601249892010, 6697560688744210, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 7832109732202826, 7356854945368514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3066
  | decide +kernel

theorem ok_root_1_8_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_7.r suffix3066 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_9.r T3_1.r T4_8.r T5_7.r ([0, 8885031277415718, 21, 0, 567, 567, 567, 567, 21, 21, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 7627465771728142, 0, 567, 567, 567, 567, 567, 567, 567, 567, 7320919415065622, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_0 T2_9 T3_1 T4_8 T5_7 suffix1024 = some suffix3134 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_9 T3_1 T4_8 T5_7 suffix1025 = some suffix3134
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1029)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1166)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1328)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix3134 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_8 ([0, 718860770957535906, 1560611628312054522, 592742328974437766, 6704472867662346, 6863291723450994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix3140 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix3140 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix3140 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix415 = some suffix3140 := by
  have h12 : allH [] run_root_1_8 suffix3140 = some suffix3140 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

theorem ok_root_1_9 : run_root_1 T4_9 suffix3140 = some suffix3144 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 0, 1274516239514983890, 8962407339838798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3144
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix3144 = some suffix3144 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3144
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix3144 = some suffix3144 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3144
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix58 = some suffix3144 := by
  have h12 : allH [] run_root_1 suffix3144 = some suffix3144 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add v.v) T1_0 T2_9 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix3144 = some suffix3146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3146
  | decide +kernel

noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_9.v).add T3_2.v).add T4_1.v).add v.v) T1_0 T2_9 T3_2 T4_1 v

theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix3146 = some suffix3146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3146
  | decide +kernel

theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix3146 = some suffix3146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3146
  | decide +kernel

theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix3146 = some suffix3146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3146
  | decide +kernel

theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix3146 = some suffix3147 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3147
  | decide +kernel

theorem ok_root_2_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_4.l suffix3148 = some suffix3151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_4.l ([0, 1551861605007892478, 1750029196602466302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3151
  | decide +kernel

theorem ok_root_2_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_4.r suffix3151 = some suffix3168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_1.l T5_4.r ([0, 827503035819106302, 8713967217024702, 944751064145010686, 81062398991580614, 935053276881588222, 53064391382740990, 1115224062073122814, 62274407071240190, 421995399927046054, 8161007684033958, 818268461313564254, 170405321318079694, 484623727662399486, 7716993353186982, 637772859410243582, 7858125726629526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3168
  | decide +kernel

theorem ok_root_2_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_4.l suffix3168 = some suffix3185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_4.l ([0, 2416182262553325566, 3271530883833614174, 2587301889554329598, 3537146710497079294, 2334748552504160254, 3172003666226114558, 2505841761111109630, 3307050511385317374, 1902649855474941950, 2757893009429209086, 2055755054060978174, 2901955832961630206, 1, 1, 2046378615856197630, 2793474029423898622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3185
  | decide +kernel

theorem ok_root_2_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_4.r suffix3185 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.l T4_1.r T5_4.r ([0, 1948581193449926654, 1498902636451720510, 2866769867751632054, 2587951311444167338, 2101827163724656638, 0, 115, 115, 115, 855680651164542730, 115, 115, 115, 115, 115, 1346572628899321442, 1463666425529131846, 115, 1445652323355493054, 8293301140814998, 8917420777846826, 115, 1080860405302265418, 115, 8996860484401034, 115, 115, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 3681296877232048954, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 0, 115, 13, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 2498948045352330014, 13, 13, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 1857929469832900606, 1165192498585268222, 2875354853920894758, 2479609833245297830, 2453240514952228862, 1634803195296644746, 3371261513755660286, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 1299862036448346110, 278701049714319286, 2452333544556339198, 2029804025482972478, 1426033692731514782, 1409623705147059218, 3110466333632896934, 0, 1499615757272159882, 1580751125468005142, 2822569501384492610, 2615927286504907598, 115, 1553738620149428870, 115, 2607131193675555366, 115, 1247493411520345578, 115, 2669565861301487026, 115, 115, 115, 115, 872878482344908930, 774458645860816106, 1715322595563648866, 1733636104186213278, 953864316841367586, 774467673881957498, 1679338144081811138, 1697616373843104542, 701209867293039602, 377931098543364058, 1525542481486159230, 1472409561813726770, 115, 485938556565460818, 115, 115, 1326382625598763006, 502980040406802430, 2307691298864738302, 1768050206476603390, 1925827430926028798, 954237032174489598, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 1, 1433801569912791038, 1, 2407029889850863614, 115, 115, 115, 115, 1, 1, 1, 115, 115, 115, 115, 0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 619380212483940350, 80060650360937542, 1975132480189861886, 666176717819223606, 115, 115, 115, 115, 1547251765673635838, 259241792921640958, 115, 1335656504574234622, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root_2_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_4.l suffix3429 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_4.l ([2462402839658487806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_2_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_4.r suffix3430 = some suffix3431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.r T4_1.l T5_4.r ([1508510274502623230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3431
  | decide +kernel

theorem ok_root_2_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_1.r T5_4.l suffix3431 = some suffix3438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_4.l.v) T1_0.l T2_9.l T3_2.r T4_1.r T5_4.l ([0, 2848476007039660030, 3816273628029087742, 3500617810586210302, 2289916318515732478, 3136046745826975742, 2982537673317953534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3438
  | decide +kernel

theorem ok_root_2_1_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.l suffix3439 = some suffix3440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.l ([2426262872277196798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3440
  | decide +kernel

theorem ok_root_2_1_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.r suffix3440 = some suffix3453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3453
  | decide +kernel

theorem ok_root_2_1_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.l suffix3453 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_2_1_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.r suffix3473 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_2_1_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.l suffix3502 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.l ([2984978545324982198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_2_1_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.r suffix3503 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.r ([3161524499892668198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_2_1_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.l suffix3504 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.l ([4610618835719706758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_2_1_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.r suffix3505 = some suffix3512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3512
  | decide +kernel

theorem ok_root_2_1_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.l suffix3512 = some suffix3513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.l ([3138082855139020282] ++ tail) = some tail from by
      intro tail
      rfl) suffix3513
  | decide +kernel

theorem ok_root_2_1_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.r suffix3513 = some suffix3542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3542
  | decide +kernel

theorem ok_root_2_1_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.l suffix3542 = some suffix3564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3564
  | decide +kernel

theorem ok_root_2_1_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.r suffix3564 = some suffix3597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3597
  | decide +kernel

theorem ok_root_2_1_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.l suffix3597 = some suffix3598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.l ([2551414979913600518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3598
  | decide +kernel

theorem ok_root_2_1_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.r suffix3598 = some suffix3605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.r ([0, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3605
  | decide +kernel

theorem ok_root_2_1_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.l suffix3605 = some suffix3606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.l ([4547102466353797822] ++ tail) = some tail from by
      intro tail
      rfl) suffix3606
  | decide +kernel

theorem ok_root_2_1_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.r suffix3606 = some suffix3631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.l T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3631
  | decide +kernel

theorem ok_root_2_1_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.l suffix3631 = some suffix3632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.l ([1777253371774770662] ++ tail) = some tail from by
      intro tail
      rfl) suffix3632
  | decide +kernel

theorem ok_root_2_1_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.r suffix3632 = some suffix3646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.l T5_4.r.r ([0, 115, 702559802303353782, 115, 161504315645630498, 115, 115, 115, 115, 5, 115, 404478707374233626, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3646
  | decide +kernel

theorem ok_root_2_1_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.l suffix3646 = some suffix3677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 5, 5, 5, 2083286525738490882, 5, 5, 5, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3677
  | decide +kernel

theorem ok_root_2_1_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.r suffix3677 = some suffix3710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.l T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 5, 801480707472888838, 3093182294790249038, 1697616648720896662, 5, 5, 115, 1706615326760382998, 115, 115, 15, 15, 115, 115, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix3710
  | decide +kernel

theorem ok_root_2_1_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.l suffix3710 = some suffix3711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.l ([2119456978244738110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3711
  | decide +kernel

theorem ok_root_2_1_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.r suffix3711 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.l T5_4.r.r ([2733683020967057426] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_2_1_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.l suffix3712 = some suffix3720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.l ([0, 115, 115, 115, 5, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3720
  | decide +kernel

theorem ok_root_2_1_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.r suffix3720 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.l T3_2.r.r T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 5, 5, 1742626823650931078, 5, 115, 115, 15, 15, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_2_1_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.l suffix3744 = some suffix3745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.l ([2529794119279206398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3745
  | decide +kernel

theorem ok_root_2_1_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.r suffix3745 = some suffix3775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.l T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 268487474605464854, 52780731256019730, 115, 115, 115, 115, 376151721338298062, 7331524181712206, 115, 115, 187457934186478838, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3775
  | decide +kernel

theorem ok_root_2_1_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.l suffix3775 = some suffix3808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3808
  | decide +kernel

theorem ok_root_2_1_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.r suffix3808 = some suffix3841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.l T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 15, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 15, 115, 15, 15, 15, 115, 115, 15, 15, 115, 115, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix3841
  | decide +kernel

theorem ok_root_2_1_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.l suffix3841 = some suffix3842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.l ([1965851315536314366] ++ tail) = some tail from by
      intro tail
      rfl) suffix3842
  | decide +kernel

theorem ok_root_2_1_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.r suffix3842 = some suffix3855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.l T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3855
  | decide +kernel

theorem ok_root_2_1_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.l suffix3855 = some suffix3869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix3869
  | decide +kernel

theorem ok_root_2_1_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.r suffix3869 = some suffix3902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_0.l.r T2_9.l.r T3_2.r.r T4_1.r.r T5_4.r.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 15, 115, 115, 115, 15, 115, 115, 15, 15, 115, 115, 115, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix3902
  | decide +kernel

theorem ok_root_2_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_4.r.v) T1_0.l T2_9.l T3_2.r T4_1.r T5_4.r suffix3438 = some suffix3902 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.l T3_2.r T4_1.r T5_4.r suffix3439 = some suffix3902
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3512)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
            · exact ok_root_2_1_4_b7_b0
            · exact ok_root_2_1_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_2_1_4_b7_b2
            · exact ok_root_2_1_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_2_1_4_b7_b4
            · exact ok_root_2_1_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_2_1_4_b7_b6
            · exact ok_root_2_1_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
            · exact ok_root_2_1_4_b7_b8
            · exact ok_root_2_1_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3564)
            · exact ok_root_2_1_4_b7_b10
            · exact ok_root_2_1_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
            · exact ok_root_2_1_4_b7_b12
            · exact ok_root_2_1_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_2_1_4_b7_b14
            · exact ok_root_2_1_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_2_1_4_b7_b16
            · exact ok_root_2_1_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
            · exact ok_root_2_1_4_b7_b18
            · exact ok_root_2_1_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3711)
            · exact ok_root_2_1_4_b7_b20
            · exact ok_root_2_1_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3720)
            · exact ok_root_2_1_4_b7_b22
            · exact ok_root_2_1_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_2_1_4_b7_b24
            · exact ok_root_2_1_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3808)
            · exact ok_root_2_1_4_b7_b26
            · exact ok_root_2_1_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3842)
            · exact ok_root_2_1_4_b7_b28
            · exact ok_root_2_1_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_2_1_4_b7_b30
            · exact ok_root_2_1_4_b7_b31

theorem ok_root_2_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_4.l suffix3902 = some suffix3902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.l.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3902
  | decide +kernel

theorem ok_root_2_1_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_4.r suffix3902 = some suffix3903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_4.r.v) T1_0.l T2_9.r T3_2.l T4_1.l T5_4.r ([431331669473751038] ++ tail) = some tail from by
      intro tail
      rfl) suffix3903
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
