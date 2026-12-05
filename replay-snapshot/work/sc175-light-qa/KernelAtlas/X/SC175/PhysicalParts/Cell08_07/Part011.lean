import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_07.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_0.v).add T5_5.v) T1_8 T2_7 T3_9 T4_0 T5_5 suffix10081 = some suffix12049 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_9 T4_0 T5_5 suffix10082 = some suffix12049
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10088)
            · exact ok_root_9_0_5_b0
            · exact ok_root_9_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
            · exact ok_root_9_0_5_b2
            · exact ok_root_9_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_9_0_5_b4
            · exact ok_root_9_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_9_0_5_b6
            · exact ok_root_9_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_9_0_5_b8
            · exact ok_root_9_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
            · exact ok_root_9_0_5_b10
            · exact ok_root_9_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10275)
            · exact ok_root_9_0_5_b12
            · exact ok_root_9_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10278)
            · exact ok_root_9_0_5_b14
            · exact ok_root_9_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10406)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10386)
            · exact ok_root_9_0_5_b16
            · exact ok_root_9_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10400)
            · exact ok_root_9_0_5_b18
            · exact ok_root_9_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
            · exact ok_root_9_0_5_b20
            · exact ok_root_9_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
            · exact ok_root_9_0_5_b22
            · exact ok_root_9_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11305)
            · exact ok_root_9_0_5_b24
            · exact ok_root_9_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11769)
            · exact ok_root_9_0_5_b26
            · exact ok_root_9_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_9_0_5_b28
            · exact ok_root_9_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12029)
            · exact ok_root_9_0_5_b30
            · exact ok_root_9_0_5_b31

theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix12049 = some suffix12055 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_6 ([0, 339084120372411354, 1159398224948108138, 6653204582399382, 1307419084501031974, 366861018200816586] ++ tail) = some tail from by
      intro tail
      rfl) suffix12055
  | decide +kernel

theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix12055 = some suffix12056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_7 ([6899640638044850] ++ tail) = some tail from by
      intro tail
      rfl) suffix12056
  | decide +kernel

theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix12056 = some suffix12057 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_8 ([5224560736394742] ++ tail) = some tail from by
      intro tail
      rfl) suffix12057
  | decide +kernel

theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix12057 = some suffix12058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_9 ([2044641672412801978] ++ tail) = some tail from by
      intro tail
      rfl) suffix12058
  | decide +kernel

theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix12058 = some suffix12058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12058
  | decide +kernel

theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix12058 = some suffix12058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12058
  | decide +kernel

theorem ok_root_9_0 : run_root_9 T4_0 suffix9625 = some suffix12058 := by
  have h12 : allH [] run_root_9_0 suffix12058 = some suffix12058 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

theorem ok_root_9_1 : run_root_9 T4_1 suffix12058 = some suffix12075 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 0, 3135730938607542278, 2801475449121243854, 2767086053124374534, 1982993594631250878, 1, 9, 3473311417239805958, 2945871497992869346, 3064384402888368134, 0, 9, 0, 2270560312434637362, 9, 6741483155880938] ++ tail) = some tail from by
      intro tail
      rfl) suffix12075
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix12075 = some suffix12077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([3027556707089080326, 3296669106381750278] ++ tail) = some tail from by
      intro tail
      rfl) suffix12077
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix12077 = some suffix12079 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([3572904717112795558, 3734581450935972798] ++ tail) = some tail from by
      intro tail
      rfl) suffix12079
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix12079 = some suffix12082 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([3645981605664659074, 3335146175861888930, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12082
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix12082 = some suffix12088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 0, 0, 3308397616311573218, 5, 3326895611025824138] ++ tail) = some tail from by
      intro tail
      rfl) suffix12088
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix12088 = some suffix12105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 0, 3118076465858486094, 2731681846315195510, 0, 3416764846060871198, 3800683046739385894, 0, 5, 3537764829966113354, 3398504414938406150, 5, 3209291907372948426, 3345362535342676882, 2616016250035363838, 3066947545860677310, 3327198225873509210] ++ tail) = some tail from by
      intro tail
      rfl) suffix12105
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix12105 = some suffix12107 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([2985609918403849982, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12107
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix12107 = some suffix12107 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12107
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix12107 = some suffix12107 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12107
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix12107 = some suffix12109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12109
  | decide +kernel

noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_11.v).add v.v) T1_8 T2_7 T3_9 T4_11 v

theorem ok_root_9_11_0 : run_root_9_11 T5_0 suffix12109 = some suffix12109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12109
  | decide +kernel

theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix12109 = some suffix12109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12109
  | decide +kernel

theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix12109 = some suffix12109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12109
  | decide +kernel

theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix12109 = some suffix12111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_3 ([0, 3426118455999328334] ++ tail) = some tail from by
      intro tail
      rfl) suffix12111
  | decide +kernel

theorem ok_root_9_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_11.l T5_4.l suffix12112 = some suffix12112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12112
  | decide +kernel

theorem ok_root_9_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_11.l T5_4.r suffix12112 = some suffix12113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_11.l T5_4.r ([8706225721743146] ++ tail) = some tail from by
      intro tail
      rfl) suffix12113
  | decide +kernel

theorem ok_root_9_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_11.r T5_4.l suffix12113 = some suffix12114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.l T4_11.r T5_4.l ([2516621116399251462] ++ tail) = some tail from by
      intro tail
      rfl) suffix12114
  | decide +kernel

theorem ok_root_9_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_11.r T5_4.r suffix12114 = some suffix12119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.l T4_11.r T5_4.r ([0, 1553290591410844446, 468266489242187210, 2228610461773852870, 1346195480425526030] ++ tail) = some tail from by
      intro tail
      rfl) suffix12119
  | decide +kernel

theorem ok_root_9_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_11.l T5_4.l suffix12119 = some suffix12119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12119
  | decide +kernel

theorem ok_root_9_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_11.l T5_4.r suffix12119 = some suffix12119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12119
  | decide +kernel

theorem ok_root_9_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_11.r T5_4.l suffix12119 = some suffix12119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_9.r T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12119
  | decide +kernel

theorem ok_root_9_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_11.r T5_4.r suffix12119 = some suffix12119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_9.r T4_11.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12119
  | decide +kernel

theorem ok_root_9_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_11.l T5_4.l suffix12119 = some suffix12120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_11.l T5_4.l ([1732977848919709138] ++ tail) = some tail from by
      intro tail
      rfl) suffix12120
  | decide +kernel

theorem ok_root_9_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_11.l T5_4.r suffix12120 = some suffix12121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_11.l T5_4.r ([521624362222598330] ++ tail) = some tail from by
      intro tail
      rfl) suffix12121
  | decide +kernel

theorem ok_root_9_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_11.r T5_4.l suffix12121 = some suffix12122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.l T4_11.r T5_4.l ([2372480097220292950] ++ tail) = some tail from by
      intro tail
      rfl) suffix12122
  | decide +kernel

theorem ok_root_9_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_11.r T5_4.r suffix12122 = some suffix12136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.l T4_11.r T5_4.r ([0, 1381609495011947802, 1516396572466386482, 1462990415362782250, 611995129875437234, 2102255117586657806, 1336836995258774594, 954338478131246346, 1462665363362518402, 926745992776751010, 2011932891193275222, 1408503566607152546, 5, 954048730544207378] ++ tail) = some tail from by
      intro tail
      rfl) suffix12136
  | decide +kernel

theorem ok_root_9_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_11.l T5_4.l suffix12136 = some suffix12136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12136
  | decide +kernel

theorem ok_root_9_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_11.l T5_4.r suffix12136 = some suffix12136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12136
  | decide +kernel

theorem ok_root_9_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_11.r T5_4.l suffix12136 = some suffix12136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_9.r T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12136
  | decide +kernel

theorem ok_root_9_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_11.r T5_4.r suffix12136 = some suffix12137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_9.r T4_11.r T5_4.r ([251671555161978482] ++ tail) = some tail from by
      intro tail
      rfl) suffix12137
  | decide +kernel

theorem ok_root_9_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_11.l T5_4.l suffix12137 = some suffix12138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_11.l T5_4.l ([2526066398451118782] ++ tail) = some tail from by
      intro tail
      rfl) suffix12138
  | decide +kernel

theorem ok_root_9_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_11.l T5_4.r suffix12138 = some suffix12139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_11.l T5_4.r ([639507347981784890] ++ tail) = some tail from by
      intro tail
      rfl) suffix12139
  | decide +kernel

theorem ok_root_9_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_11.r T5_4.l suffix12139 = some suffix12140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.l T4_11.r T5_4.l ([2976074998872526854] ++ tail) = some tail from by
      intro tail
      rfl) suffix12140
  | decide +kernel

theorem ok_root_9_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_11.r T5_4.r suffix12140 = some suffix12150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.l T4_11.r T5_4.r ([0, 1769910468450112038, 1778786335163675126, 756601526125442450, 2489985589235806214, 1544731036082852390, 2184056709913834022, 1211464123186984410, 2787266381341052966, 2048878352792605510] ++ tail) = some tail from by
      intro tail
      rfl) suffix12150
  | decide +kernel

theorem ok_root_9_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_11.l T5_4.l suffix12150 = some suffix12150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12150
  | decide +kernel

theorem ok_root_9_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_11.l T5_4.r suffix12150 = some suffix12150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12150
  | decide +kernel

theorem ok_root_9_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_11.r T5_4.l suffix12150 = some suffix12150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_9.r T4_11.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12150
  | decide +kernel

theorem ok_root_9_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_11.r T5_4.r suffix12150 = some suffix12150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_9.r T4_11.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12150
  | decide +kernel

theorem ok_root_9_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_11.l T5_4.l suffix12150 = some suffix12155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_11.l T5_4.l ([0, 1796458342583890670, 1607070307355456602, 2148010775229231542, 1877514142240207694] ++ tail) = some tail from by
      intro tail
      rfl) suffix12155
  | decide +kernel

theorem ok_root_9_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.l T4_11.l T5_4.r suffix12155 = some suffix12165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.l T4_11.l T5_4.r ([0, 855540486419510634, 8846568047818922, 783122930643924698, 8548067292264858, 1202457386875008282, 198155146770831626, 90069261526538586, 711565786765768314, 8696897370913370] ++ tail) = some tail from by
      intro tail
      rfl) suffix12165
  | decide +kernel

theorem ok_root_9_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_11.r T5_4.l suffix12165 = some suffix12179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.l T4_11.r T5_4.l ([0, 2336670309916078366, 2759700820575219718, 2165270250621235838, 2651434624432992438, 5, 2670120554865831942, 2966865867141926918, 2894791096833888262, 2471672625412174150, 3056599763764580358, 2912686791196536838, 2084661742536749654, 2624838619965157478] ++ tail) = some tail from by
      intro tail
      rfl) suffix12179
  | decide +kernel

theorem ok_root_9_11_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix12180 = some suffix12181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.l ([1616358406673658670] ++ tail) = some tail from by
      intro tail
      rfl) suffix12181
  | decide +kernel

theorem ok_root_9_11_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix12181 = some suffix12182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.r ([423335805683955258] ++ tail) = some tail from by
      intro tail
      rfl) suffix12182
  | decide +kernel

theorem ok_root_9_11_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix12182 = some suffix12183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.l ([2318629548981219558] ++ tail) = some tail from by
      intro tail
      rfl) suffix12183
  | decide +kernel

theorem ok_root_9_11_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix12183 = some suffix12216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.r ([0, 279, 743, 279, 279, 1355290168264750098, 743, 279, 279, 279, 279, 279, 279, 279, 743, 279, 279, 743, 743, 279, 279, 1400607051536659302, 743, 279, 279, 279, 743, 279, 279, 1337310894064923638, 743, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix12216
  | decide +kernel

theorem ok_root_9_11_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix12216 = some suffix12216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12216
  | decide +kernel

theorem ok_root_9_11_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix12216 = some suffix12217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.r ([225177061746808658] ++ tail) = some tail from by
      intro tail
      rfl) suffix12217
  | decide +kernel

theorem ok_root_9_11_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix12217 = some suffix12218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.l ([1994642646873665990] ++ tail) = some tail from by
      intro tail
      rfl) suffix12218
  | decide +kernel

theorem ok_root_9_11_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix12218 = some suffix12219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.r ([972756617118348362] ++ tail) = some tail from by
      intro tail
      rfl) suffix12219
  | decide +kernel

theorem ok_root_9_11_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix12219 = some suffix12220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.l ([1480943215417750666] ++ tail) = some tail from by
      intro tail
      rfl) suffix12220
  | decide +kernel

theorem ok_root_9_11_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix12220 = some suffix12221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.r ([521887935775971210] ++ tail) = some tail from by
      intro tail
      rfl) suffix12221
  | decide +kernel

theorem ok_root_9_11_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix12221 = some suffix12222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.l ([2174171965537907294] ++ tail) = some tail from by
      intro tail
      rfl) suffix12222
  | decide +kernel

theorem ok_root_9_11_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix12222 = some suffix12255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.r ([0, 279, 743, 279, 279, 1264831937294365970, 743, 279, 279, 1480565438432613730, 1142782418268935946, 279, 279, 1228636357820151202, 872852133261391682, 279, 279, 1516971823709811754, 743, 279, 279, 1265033878377067674, 549251971618436738, 279, 279, 363, 363, 279, 279, 363, 557960584411182890, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix12255
  | decide +kernel

theorem ok_root_9_11_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix12255 = some suffix12256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.l ([1080403988752364914] ++ tail) = some tail from by
      intro tail
      rfl) suffix12256
  | decide +kernel

theorem ok_root_9_11_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix12256 = some suffix12257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.r ([8855441073150034] ++ tail) = some tail from by
      intro tail
      rfl) suffix12257
  | decide +kernel

theorem ok_root_9_11_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix12257 = some suffix12258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.l ([1814209090180608806] ++ tail) = some tail from by
      intro tail
      rfl) suffix12258
  | decide +kernel

theorem ok_root_9_11_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix12258 = some suffix12259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.r ([891279235673486754] ++ tail) = some tail from by
      intro tail
      rfl) suffix12259
  | decide +kernel

theorem ok_root_9_11_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.l suffix12259 = some suffix12260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.l ([1905018619683647966] ++ tail) = some tail from by
      intro tail
      rfl) suffix12260
  | decide +kernel

theorem ok_root_9_11_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.r suffix12260 = some suffix12261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.l T5_4.r.r ([846673153994536586] ++ tail) = some tail from by
      intro tail
      rfl) suffix12261
  | decide +kernel

theorem ok_root_9_11_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.l suffix12261 = some suffix12262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.l ([2661095712111800326] ++ tail) = some tail from by
      intro tail
      rfl) suffix12262
  | decide +kernel

theorem ok_root_9_11_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.r suffix12262 = some suffix12295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.l T4_11.r.r T5_4.r.r ([0, 1796932194401120846, 687, 279, 279, 1616788132147704670, 743, 279, 279, 1670664819771962014, 743, 279, 279, 1427637342473982822, 855680421750904346, 279, 279, 2075935134652363534, 687, 2571032026684862942, 687, 1895782353489605606, 1337511921656432162, 2345896025764598486, 1904640019439387882, 1896011171773469270, 687, 2553246326292443246, 687, 1679838372546777966, 1107881426104153682, 2238064721128927694, 1670751905702392930] ++ tail) = some tail from by
      intro tail
      rfl) suffix12295
  | decide +kernel

theorem ok_root_9_11_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.l suffix12295 = some suffix12296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.l ([1580759214844597150] ++ tail) = some tail from by
      intro tail
      rfl) suffix12296
  | decide +kernel

theorem ok_root_9_11_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.r suffix12296 = some suffix12297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.l T5_4.r.r ([639507305065617258] ++ tail) = some tail from by
      intro tail
      rfl) suffix12297
  | decide +kernel

theorem ok_root_9_11_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.l suffix12297 = some suffix12298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.l ([2310139907160297710] ++ tail) = some tail from by
      intro tail
      rfl) suffix12298
  | decide +kernel

theorem ok_root_9_11_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.r suffix12298 = some suffix12299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_9.l.r T4_11.r.r T5_4.r.r ([1391607987888952426] ++ tail) = some tail from by
      intro tail
      rfl) suffix12299
  | decide +kernel

theorem ok_root_9_11_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.l suffix12299 = some suffix12332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.l ([0, 363, 363, 363, 363, 1427374064841782126, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix12332
  | decide +kernel

theorem ok_root_9_11_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.r suffix12332 = some suffix12365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.l T5_4.r.r ([0, 363, 8802467566623066, 363, 363, 315249097201850210, 8811074915883386, 363, 153119570771064898, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 8977660116879834, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix12365
  | decide +kernel

theorem ok_root_9_11_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.l suffix12365 = some suffix12398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.l ([0, 363, 363, 2795615276932993030, 279, 2255631716133630262, 363, 2606727743496253486, 279, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 2768865778718265350, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix12398
  | decide +kernel

theorem ok_root_9_11_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.r suffix12398 = some suffix12431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.l T4_11.r.r T5_4.r.r ([0, 363, 363, 279, 279, 363, 576457721029318274, 279, 279, 363, 363, 279, 279, 363, 363, 279, 279, 363, 363, 363, 363, 363, 363, 363, 279, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix12431
  | decide +kernel

theorem ok_root_9_11_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.l suffix12431 = some suffix12432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.l ([1175356830071649466] ++ tail) = some tail from by
      intro tail
      rfl) suffix12432
  | decide +kernel

theorem ok_root_9_11_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.r suffix12432 = some suffix12433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.l T5_4.r.r ([144112062517721250] ++ tail) = some tail from by
      intro tail
      rfl) suffix12433
  | decide +kernel

theorem ok_root_9_11_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.l suffix12433 = some suffix12434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.l ([2039660862049874454] ++ tail) = some tail from by
      intro tail
      rfl) suffix12434
  | decide +kernel

theorem ok_root_9_11_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.r suffix12434 = some suffix12466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_9.l.r T4_11.r.r T5_4.r.r ([0, 1053838882354672802, 513407146113185554, 279, 279, 441349401969366938, 1364586887611593638, 873694708616508914, 363, 363, 279, 279, 657522411234555386, 171133857628272674, 1211297902333260858, 603479189994944090, 1283521948616840338, 738586608494892850, 1787924823557337710, 1220471450972296522, 1143910274411476322, 657521720821938074, 1589766388539069326, 1098874200987547130, 363, 363, 363, 363, 864687517976851938, 360284565886203962, 1337565238425105374, 810644262444529266] ++ tail) = some tail from by
      intro tail
      rfl) suffix12466
  | decide +kernel

theorem ok_root_9_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.l T4_11.r T5_4.r suffix12179 = some suffix12466 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_9.l T4_11.r T5_4.r suffix12180 = some suffix12466
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12259)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12181)
            · exact ok_root_9_11_4_b27_b0
            · exact ok_root_9_11_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12183)
            · exact ok_root_9_11_4_b27_b2
            · exact ok_root_9_11_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12216)
            · exact ok_root_9_11_4_b27_b4
            · exact ok_root_9_11_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12218)
            · exact ok_root_9_11_4_b27_b6
            · exact ok_root_9_11_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12220)
            · exact ok_root_9_11_4_b27_b8
            · exact ok_root_9_11_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12222)
            · exact ok_root_9_11_4_b27_b10
            · exact ok_root_9_11_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12256)
            · exact ok_root_9_11_4_b27_b12
            · exact ok_root_9_11_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12258)
            · exact ok_root_9_11_4_b27_b14
            · exact ok_root_9_11_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12299)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12260)
            · exact ok_root_9_11_4_b27_b16
            · exact ok_root_9_11_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12262)
            · exact ok_root_9_11_4_b27_b18
            · exact ok_root_9_11_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12296)
            · exact ok_root_9_11_4_b27_b20
            · exact ok_root_9_11_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
            · exact ok_root_9_11_4_b27_b22
            · exact ok_root_9_11_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
            · exact ok_root_9_11_4_b27_b24
            · exact ok_root_9_11_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12398)
            · exact ok_root_9_11_4_b27_b26
            · exact ok_root_9_11_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
            · exact ok_root_9_11_4_b27_b28
            · exact ok_root_9_11_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12434)
            · exact ok_root_9_11_4_b27_b30
            · exact ok_root_9_11_4_b27_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
