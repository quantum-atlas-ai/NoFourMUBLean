import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_03.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_1_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_5.l suffix2960 = some suffix2961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_5.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2961
  | decide +kernel

theorem ok_root_4_1_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_5.r suffix2961 = some suffix2961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2961
  | decide +kernel

theorem ok_root_4_1_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_5.l suffix2961 = some suffix2962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_5.l ([6000073313491234] ++ tail) = some tail from by
      intro tail
      rfl) suffix2962
  | decide +kernel

theorem ok_root_4_1_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_5.r suffix2962 = some suffix2962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2962
  | decide +kernel

theorem ok_root_4_1_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_5.l suffix2962 = some suffix2963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_5.l ([5930400496334690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2963
  | decide +kernel

theorem ok_root_4_1_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_5.r suffix2963 = some suffix2963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2963
  | decide +kernel

theorem ok_root_4_1_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_5.l suffix2963 = some suffix2964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_5.l ([788690071539283738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2964
  | decide +kernel

theorem ok_root_4_1_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_5.r suffix2964 = some suffix2965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_5.r ([5649217502295586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2965
  | decide +kernel

theorem ok_root_4_1_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_5.l suffix2965 = some suffix2966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_5.l ([538364881979889770] ++ tail) = some tail from by
      intro tail
      rfl) suffix2966
  | decide +kernel

theorem ok_root_4_1_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_5.r suffix2966 = some suffix2967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_5.r ([6993967291234058] ++ tail) = some tail from by
      intro tail
      rfl) suffix2967
  | decide +kernel

theorem ok_root_4_1_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_5.l suffix2967 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_5.l ([0, 1208556801469249850, 6017601159223250, 537015463335425994, 13, 1650182243784767354, 2055251123432986522] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_4_1_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_5.r suffix2974 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_5.r ([123717537983502018] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_4_1_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_5.l suffix2975 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_5.l ([0, 1577466184158078466, 21, 9, 9, 1811943433987654850, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_4_1_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_5.r suffix2982 = some suffix2983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_5.r ([285742366021276834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2983
  | decide +kernel

theorem ok_root_4_1_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_5.l suffix2983 = some suffix3000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_5.l ([0, 1946457750954288674, 1095260404721366282, 2243387372910720578, 1495772788042462514, 9, 1693931644092945334, 2513278457751725290, 1972882056206881782, 2802558751543395906, 2117933018871997690, 2973427196416886370, 2369875035951215914, 9, 9, 3027075315083617522, 2576706938505970654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3000
  | decide +kernel

theorem ok_root_4_1_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_5.r suffix3000 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_5.r ([6383137118009006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_4_1_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_1.v).add T5_5.v) T1_11 T2_3 T3_4 T4_1 T5_5 suffix1143 = some suffix3001 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_3 T3_4 T4_1 T5_5 suffix1144 = some suffix3001
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2960)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
            · exact ok_root_4_1_5_b0
            · exact ok_root_4_1_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_4_1_5_b2
            · exact ok_root_4_1_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_4_1_5_b4
            · exact ok_root_4_1_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1576)
            · exact ok_root_4_1_5_b6
            · exact ok_root_4_1_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_4_1_5_b8
            · exact ok_root_4_1_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2121)
            · exact ok_root_4_1_5_b10
            · exact ok_root_4_1_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_4_1_5_b12
            · exact ok_root_4_1_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
            · exact ok_root_4_1_5_b14
            · exact ok_root_4_1_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
            · exact ok_root_4_1_5_b16
            · exact ok_root_4_1_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_4_1_5_b18
            · exact ok_root_4_1_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
            · exact ok_root_4_1_5_b20
            · exact ok_root_4_1_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_4_1_5_b22
            · exact ok_root_4_1_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
            · exact ok_root_4_1_5_b24
            · exact ok_root_4_1_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2974)
            · exact ok_root_4_1_5_b26
            · exact ok_root_4_1_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
            · exact ok_root_4_1_5_b28
            · exact ok_root_4_1_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_4_1_5_b30
            · exact ok_root_4_1_5_b31

theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix3001 = some suffix3007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_6 ([0, 7426147599422522, 7346871085134662, 1105363361299312646, 6853714966533610, 276471722062820078] ++ tail) = some tail from by
      intro tail
      rfl) suffix3007
  | decide +kernel

theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix3007 = some suffix3008 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_7 ([944856669257461766] ++ tail) = some tail from by
      intro tail
      rfl) suffix3008
  | decide +kernel

theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix3008 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_8 ([2390635284371583750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix3009 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_1_10 : run_root_4_1 T5_10 suffix3009 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_1_11 : run_root_4_1 T5_11 suffix3009 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix377 = some suffix3009 := by
  have h12 : allH [] run_root_4_1 suffix3009 = some suffix3009 := rfl
  have h11 := prepend (f := run_root_4_1) ok_root_4_1_11 h12
  have h10 := prepend (f := run_root_4_1) ok_root_4_1_10 h11
  have h9 := prepend (f := run_root_4_1) ok_root_4_1_9 h10
  have h8 := prepend (f := run_root_4_1) ok_root_4_1_8 h9
  have h7 := prepend (f := run_root_4_1) ok_root_4_1_7 h8
  have h6 := prepend (f := run_root_4_1) ok_root_4_1_6 h7
  have h5 := prepend (f := run_root_4_1) ok_root_4_1_5 h6
  have h4 := prepend (f := run_root_4_1) ok_root_4_1_4 h5
  have h3 := prepend (f := run_root_4_1) ok_root_4_1_3 h4
  have h2 := prepend (f := run_root_4_1) ok_root_4_1_2 h3
  have h1 := prepend (f := run_root_4_1) ok_root_4_1_1 h2
  have h0 := prepend (f := run_root_4_1) ok_root_4_1_0 h1
  exact h0

noncomputable def run_root_4_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_2.v).add v.v) T1_11 T2_3 T3_4 T4_2 v

theorem ok_root_4_2_0 : run_root_4_2 T5_0 suffix3009 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_2_1 : run_root_4_2 T5_1 suffix3009 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_2_2 : run_root_4_2 T5_2 suffix3009 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_2_3 : run_root_4_2 T5_3 suffix3009 = some suffix3009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3009
  | decide +kernel

theorem ok_root_4_2_4 : run_root_4_2 T5_4 suffix3009 = some suffix3075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_4 ([0, 0, 1306049598891981506, 2047897586553671574, 2612919022264630082, 0, 17, 3562352510656407482, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 2963374331120174810, 17, 2666136635731543802, 0, 13, 0, 475, 51, 51, 51, 475, 475, 475, 475, 475, 475, 13, 0, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 51, 3742592892089771698, 3463344379180549266, 17, 4130834407724353178, 4058609687801816818, 3860109278981506202, 3315041215739160346, 3269654221853115770, 13, 3679445379154425682, 2873802346091108402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3075
  | decide +kernel

theorem ok_root_4_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_2.l T5_5.l suffix3076 = some suffix3113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_2.l T5_5.l ([0, 365625302891624706, 620481800702353406, 7707662736604534, 0, 475, 475, 51, 475, 475, 475, 475, 475, 51, 475, 51, 475, 475, 475, 475, 475, 475, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 1585905823471630866, 1067851069607901506, 275684865771304986] ++ tail) = some tail from by
      intro tail
      rfl) suffix3113
  | decide +kernel

theorem ok_root_4_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_2.l T5_5.r suffix3113 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_2.l T5_5.r ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_4_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_2.r T5_5.l suffix3115 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_4_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_2.r T5_5.r suffix3115 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_4_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_2.l T5_5.l suffix3115 = some suffix3157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_2.l T5_5.l ([0, 1495202072175859090, 590031916288177322, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 51, 475, 51, 475, 51, 475, 51, 51, 51, 51, 1161935828868289478, 2323863733722690994, 1567259597586764938, 2495000914892416006, 1981590935371608814, 17, 17, 1963575634986128866, 1148424677958153434, 17, 1864497138909942790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3157
  | decide +kernel

theorem ok_root_4_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_2.l T5_5.r suffix3157 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_2.l T5_5.r ([0, 491322211907400606, 1378108997679919574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_4_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_2.r T5_5.l suffix3160 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_2.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_4_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_2.r T5_5.r suffix3161 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_4_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_2.l T5_5.l suffix3161 = some suffix3295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_2.l T5_5.l ([0, 2102191470741606046, 638882978062548926, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 903, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 2874624779626854818, 0, 475, 903, 475, 903, 475, 13, 2408339488794725518, 2624270378392439838, 0, 475, 475, 475, 475, 475, 475, 475, 903, 475, 475, 475, 0, 475, 903, 903, 903, 475, 475, 475, 475, 903, 903, 903, 903, 475, 903, 903, 903, 475, 475, 475, 903, 475, 475, 475, 475, 903, 903, 475, 475, 475, 903, 3388615679268997330, 0, 903, 903, 903, 903, 903, 903, 903, 475, 903, 903, 2370116068878473522, 1140374624731658210, 13, 13, 2586623102602467194, 2784614360321923010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3295
  | decide +kernel

theorem ok_root_4_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_2.l T5_5.r suffix3295 = some suffix3348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_2.l T5_5.r ([0, 7940621662133582, 0, 475, 903, 475, 903, 903, 475, 903, 475, 5, 5, 1107458902501924374, 8300608666713142, 1742035441537203526, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 903, 903, 903, 1219, 903, 903, 903, 903, 903, 1565574100150121566, 2298120545549415594, 5, 366007358154864370, 1245808253484890978, 1604425303034115426, 852413272639403114, 2009454377009411522] ++ tail) = some tail from by
      intro tail
      rfl) suffix3348
  | decide +kernel

theorem ok_root_4_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_2.r T5_5.l suffix3348 = some suffix3349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_2.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3349
  | decide +kernel

theorem ok_root_4_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_2.r T5_5.r suffix3349 = some suffix3350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_2.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3350
  | decide +kernel

theorem ok_root_4_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_2.l T5_5.l suffix3350 = some suffix3566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_2.l T5_5.l ([0, 0, 51, 475, 51, 51, 51, 51, 51, 51, 475, 475, 51, 475, 51, 475, 51, 51, 475, 475, 51, 475, 51, 475, 51, 51, 475, 475, 475, 475, 475, 475, 51, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 51, 475, 51, 51, 475, 475, 51, 51, 903, 51, 475, 475, 0, 475, 475, 475, 475, 475, 903, 475, 475, 903, 903, 475, 475, 475, 475, 475, 475, 3035485217531675454, 2567137648291484158, 3062454004227056622, 2675144797084291774, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 13, 475, 475, 475, 4211794601475441698, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 903, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 3788095046933914874, 0, 475, 903, 903, 903, 475, 475, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 475, 475, 475, 903, 903, 475, 903, 475, 475, 903, 903, 3499768940255986478, 3125970566321553870, 3535577774819992454, 3197825790090510902, 2693457081757898170, 1972837766504346738, 2864347482504148490, 2215794540201612490, 2846307438744724562, 2368961449162904390, 17, 2513015012913714158, 3369506512063530450, 2018976035340154982, 3459340924200134170, 2963875189151012018, 3306087527481959498, 2918769558572360478, 3350903587070477474, 3008639198030644094] ++ tail) = some tail from by
      intro tail
      rfl) suffix3566
  | decide +kernel

theorem ok_root_4_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_2.l T5_5.r suffix3566 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_2.l T5_5.r ([0, 0, 475, 475, 903, 475, 475, 903, 475, 475, 903, 475, 903, 475, 475, 475, 903, 475, 475, 475, 475, 725658857702945118, 1603288377837154814, 2062805253907460318, 1594554390117224454, 2242799610872861054, 0, 475, 903, 903, 903, 475, 903, 475, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 903, 475, 903, 475, 903, 475, 903, 475, 903, 903, 903, 475, 903, 475, 903, 1982364648170049542, 0, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 475, 903, 903, 903, 903, 903, 2180241462350393390, 2747721334958076062, 2396607998919323654, 2846598156491215118, 2522427270668439566, 1189220837320659798, 5, 1513233599627588526, 1864620241505964630, 1369321391706001814, 2080669800932446958, 2243502216041493278, 1712104355097211422, 2441440602830984054, 5, 2513489941941555734, 2144265467659047222, 2648395569083560574, 2297194289403531678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_4_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_2.r T5_5.l suffix3663 = some suffix3667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_2.r T5_5.l ([0, 3423013652724298662, 3589453758681760742, 3269716181051662998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3667
  | decide +kernel

theorem ok_root_4_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_2.r T5_5.r suffix3667 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_2.r T5_5.r ([0, 2873548775626297830, 2936502963141693806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_2.l T5_5.l suffix3670 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_2.l T5_5.r suffix3670 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_2.r T5_5.l suffix3670 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_2.r T5_5.r suffix3670 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_2.l T5_5.l suffix3670 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_2.l T5_5.l ([1666337784710313802] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_4_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_2.l T5_5.r suffix3671 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_4_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_2.r T5_5.l suffix3671 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_4_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_2.r T5_5.r suffix3671 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_4_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_2.l T5_5.l suffix3671 = some suffix3672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_2.l T5_5.l ([2118336702202460274] ++ tail) = some tail from by
      intro tail
      rfl) suffix3672
  | decide +kernel

theorem ok_root_4_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_2.l T5_5.r suffix3672 = some suffix3673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_2.l T5_5.r ([969839701743630050] ++ tail) = some tail from by
      intro tail
      rfl) suffix3673
  | decide +kernel

theorem ok_root_4_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_2.r T5_5.l suffix3673 = some suffix3673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3673
  | decide +kernel

theorem ok_root_4_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_2.r T5_5.r suffix3673 = some suffix3673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3673
  | decide +kernel

theorem ok_root_4_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_2.l T5_5.l suffix3673 = some suffix3674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_2.l T5_5.l ([2360454016597956194] ++ tail) = some tail from by
      intro tail
      rfl) suffix3674
  | decide +kernel

theorem ok_root_4_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_2.l T5_5.r suffix3674 = some suffix3682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_2.l T5_5.r ([0, 1157774547068114066, 1711497656606905214, 2036345231707001954, 1531977721670259614, 2324312171744514886, 1928066099697767046, 2477232214575846302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3682
  | decide +kernel

theorem ok_root_4_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_2.r T5_5.l suffix3682 = some suffix3682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3682
  | decide +kernel

theorem ok_root_4_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_2.r T5_5.r suffix3682 = some suffix3683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_2.r T5_5.r ([2306138640402199834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3683
  | decide +kernel

theorem ok_root_4_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_2.v).add T5_5.v) T1_11 T2_3 T3_4 T4_2 T5_5 suffix3075 = some suffix3683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_3 T3_4 T4_2 T5_5 suffix3076 = some suffix3683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
            · exact ok_root_4_2_5_b0
            · exact ok_root_4_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_4_2_5_b2
            · exact ok_root_4_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_4_2_5_b4
            · exact ok_root_4_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_4_2_5_b6
            · exact ok_root_4_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
            · exact ok_root_4_2_5_b8
            · exact ok_root_4_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_4_2_5_b10
            · exact ok_root_4_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3566)
            · exact ok_root_4_2_5_b12
            · exact ok_root_4_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_4_2_5_b14
            · exact ok_root_4_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_2_5_b16
            · exact ok_root_4_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_2_5_b18
            · exact ok_root_4_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
            · exact ok_root_4_2_5_b20
            · exact ok_root_4_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
            · exact ok_root_4_2_5_b22
            · exact ok_root_4_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3672)
            · exact ok_root_4_2_5_b24
            · exact ok_root_4_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
            · exact ok_root_4_2_5_b26
            · exact ok_root_4_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_4_2_5_b28
            · exact ok_root_4_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_4_2_5_b30
            · exact ok_root_4_2_5_b31

theorem ok_root_4_2_6 : run_root_4_2 T5_6 suffix3683 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_6 ([0, 0, 0, 1032495882961711894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_4_2_7 : run_root_4_2 T5_7 suffix3687 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_4_2_8 : run_root_4_2 T5_8 suffix3687 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_4_2_9 : run_root_4_2 T5_9 suffix3687 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_4_2_10 : run_root_4_2 T5_10 suffix3687 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_4_2_11 : run_root_4_2 T5_11 suffix3687 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix3009 = some suffix3687 := by
  have h12 : allH [] run_root_4_2 suffix3687 = some suffix3687 := rfl
  have h11 := prepend (f := run_root_4_2) ok_root_4_2_11 h12
  have h10 := prepend (f := run_root_4_2) ok_root_4_2_10 h11
  have h9 := prepend (f := run_root_4_2) ok_root_4_2_9 h10
  have h8 := prepend (f := run_root_4_2) ok_root_4_2_8 h9
  have h7 := prepend (f := run_root_4_2) ok_root_4_2_7 h8
  have h6 := prepend (f := run_root_4_2) ok_root_4_2_6 h7
  have h5 := prepend (f := run_root_4_2) ok_root_4_2_5 h6
  have h4 := prepend (f := run_root_4_2) ok_root_4_2_4 h5
  have h3 := prepend (f := run_root_4_2) ok_root_4_2_3 h4
  have h2 := prepend (f := run_root_4_2) ok_root_4_2_2 h3
  have h1 := prepend (f := run_root_4_2) ok_root_4_2_1 h2
  have h0 := prepend (f := run_root_4_2) ok_root_4_2_0 h1
  exact h0

theorem ok_root_4_3 : run_root_4 T4_3 suffix3687 = some suffix3688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3688
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix3688 = some suffix3688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3688
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix3688 = some suffix3688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3688
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix3688 = some suffix3688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3688
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix3688 = some suffix3689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([2003015522819102626] ++ tail) = some tail from by
      intro tail
      rfl) suffix3689
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix3689 = some suffix3690 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([1264359213844740442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3690
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix3690 = some suffix3693 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([1669665588180109882, 701409260993591842, 7661611056855506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3693
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix3693 = some suffix3696 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([13, 1525242537460615794, 223851779633834634] ++ tail) = some tail from by
      intro tail
      rfl) suffix3696
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix3696 = some suffix3699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([2137450612078365298, 1182978029338798850, 7531134696671666] ++ tail) = some tail from by
      intro tail
      rfl) suffix3699
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix352 = some suffix3699 := by
  have h12 : allH [] run_root_4 suffix3699 = some suffix3699 := rfl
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

theorem ok_root_5 : run_root T3_5 suffix3699 = some suffix3748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2338724402655492342, 0, 0, 2317738532065038342, 2785347554877609098, 3287634781289715674, 3017418392508324170, 0, 2189143323235681706, 2621101541056775706, 3009646642737849586, 3305964691416999090, 2783511421989447346, 0, 1207693070753215214, 1981590643397718950, 1121781698925588774, 2298166077293216070, 1794176601294016518, 2765779344565514654, 2234917890400022534, 1567259099731072458, 1658575112534840418, 2207297256643966090, 1604167119664771750, 0, 2812289618798441382, 2900324853585876962, 0, 3305648048829130114, 0, 2476986455884404042, 1927547585149080326, 3089475473134301878, 2702518066813120518, 3179547491040334930, 3053446925122982270, 2639115098088912178, 2170969736059958078, 0, 2316040038400724998, 3242598125406062562, 0, 1516296911020288722, 7741162809322026, 2308534621469027042, 9, 7540351645944090, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3748
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3748 = some suffix3755 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2522630509993915214, 2855289432627812282, 2612094787116406290, 2639116315867166938, 17, 17, 4156828987335623430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3755
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3755 = some suffix3774 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 17, 17, 0, 0, 0, 3080469915503938854, 3179548948983319718, 3643419842996063210, 0, 3386714334785145950, 21, 3953091771981896426, 0, 0, 21, 21, 3896882663153770502, 3662933079987118086] ++ tail) = some tail from by
      intro tail
      rfl) suffix3774
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3774 = some suffix3838 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([17, 0, 3017419431310355558, 3134512970526469238, 3508311765912206622, 0, 0, 3125506049325468870, 3278628274113662062, 3260983619193580646, 0, 3314657448980736818, 3098484692213288142, 3359693342543666326, 3107958212224339070, 3616398881003572374, 3125505814112652186, 3395722018868374154, 3215578000151202730, 3377707903910152970, 0, 3526326138199522430, 0, 5, 4255909840221650038, 3742499019072858546, 3760513855844276938, 3502174721603017298, 0, 0, 3707587332382632226, 3415025103755487698, 3805893524644358282, 0, 4608166138887538410, 4610132194311570978, 4402516973305468658, 3862288218978673842, 4607692434633205106, 0, 4187367059979507634, 3564671847651745798, 3182666492573910690, 0, 3057097394189231602, 3354554639993295830, 0, 2832724588095821386, 2283137811793432582, 2525305536244353474, 0, 0, 0, 1346134184031440902, 305926331377463302, 1705867666149879814, 0, 117037997794260058, 0, 315248832537080398, 0, 0, 0, 7144638337926954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3838
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3838 = some suffix3976 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3323919453116177274, 0, 3314658033246362630, 0, 5, 0, 3062455868402076982, 0, 3198435340832066034, 0, 3546500642128271938, 3653707922749323394, 0, 3444203559715871058, 3610793835435405318, 9, 0, 4610812887219574218, 3236806075758732858, 1985100471138930694, 688516457721493250, 2688161649083733914, 2057623209666146374, 1914000876767277430, 8968386989619698, 1886273775783451042, 0, 0, 1499078556854810986, 1634679417747479282, 0, 1008775536903451834, 8863252220970202, 647801472002042714, 2281908846906509314, 1264711106659676694, 1747365876864197846, 0, 566938987658967682, 8369590958472758, 0, 21, 8547004425234674, 21, 21, 513406301430666490, 8282386533718586, 8520865799530010, 21, 972368508093650858, 116508656144178286, 8704905265498090, 7931329310731082, 7601467014663214, 1282303243106466902, 881584030904303110, 8114497007742590, 7811649820855990, 2038564933170326114, 0, 2255142335966090618, 1053503670881473430, 224208037026462074, 2299984818125915994, 2065551346462054850, 1588886668447704794, 1106610081559206594, 2605983302417196794, 2479530668769417530, 0, 349495204194951166, 2065463385623677794, 1858359375206214686, 0, 13, 2110560954481646186, 1831821563396761746, 1489292904541088610, 13, 1966771222400756130, 1696396914706844602, 13, 2479583445302200794, 13, 1443931452749983046, 1254885821726346494, 0, 0, 7993426962311090, 530550249146975522, 1201705392419513926, 0, 0, 21, 21, 0, 8283440216099282, 21, 21, 7434522054610206, 0, 8494280710980778, 21, 8792390355896010, 7768224261745490, 21, 21, 2020849603001845322, 1741028291263793674, 764649589098530402, 7213646193396730, 0, 21, 6880575338048426, 0, 423052500025796930, 8044438004067702, 8274472974068146, 21, 1080120648323279522, 494415201737920062, 8502553051298730, 7838859527581126, 2209833661294364706, 2002289846049729210, 1080015096154581194, 511862253165768134, 13, 2137433019133725474, 1597643179674970698, 1236941792702516606, 250380983980363774, 7134811858079534, 6871280739356374, 7512102619754182, 0, 61019302830878718, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3976
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_03
