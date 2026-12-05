import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_07.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_11.r suffix9125 = some suffix9138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_11.r ([0, 3832359061790136650, 0, 799, 0, 799, 799, 0, 799, 799, 799, 799, 3407807995764021842] ++ tail) = some tail from by
      intro tail
      rfl) suffix9138
  | decide +kernel

theorem ok_root_2_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_8.v).add T5_11.v) T1_10 T2_7 T3_2 T4_8 T5_11 suffix7181 = some suffix9138 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_2 T4_8 T5_11 suffix7182 = some suffix9138
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7491)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_2_8_11_b0
            · exact ok_root_2_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
            · exact ok_root_2_8_11_b2
            · exact ok_root_2_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
            · exact ok_root_2_8_11_b4
            · exact ok_root_2_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7333)
            · exact ok_root_2_8_11_b6
            · exact ok_root_2_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
            · exact ok_root_2_8_11_b8
            · exact ok_root_2_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
            · exact ok_root_2_8_11_b10
            · exact ok_root_2_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
            · exact ok_root_2_8_11_b12
            · exact ok_root_2_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7489)
            · exact ok_root_2_8_11_b14
            · exact ok_root_2_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7904)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7539)
            · exact ok_root_2_8_11_b16
            · exact ok_root_2_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7541)
            · exact ok_root_2_8_11_b18
            · exact ok_root_2_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7883)
            · exact ok_root_2_8_11_b20
            · exact ok_root_2_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7901)
            · exact ok_root_2_8_11_b22
            · exact ok_root_2_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_2_8_11_b24
            · exact ok_root_2_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_2_8_11_b26
            · exact ok_root_2_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
            · exact ok_root_2_8_11_b28
            · exact ok_root_2_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9125)
            · exact ok_root_2_8_11_b30
            · exact ok_root_2_8_11_b31

theorem ok_root_2_8 : run_root_2 T4_8 suffix6629 = some suffix9138 := by
  have h12 : allH [] run_root_2_8 suffix9138 = some suffix9138 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

theorem ok_root_2_9 : run_root_2 T4_9 suffix9138 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0, 0, 1053839513188027910] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix189 = some suffix9142 := by
  have h12 : allH [] run_root_2 suffix9142 = some suffix9142 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add v.v) T1_10 T2_7 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix9142 = some suffix9142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9142
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix9142 = some suffix9145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([3047938753624334342, 0, 2948495468678111238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9145
  | decide +kernel

noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_7 T3_3 T4_7 v

theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix9145 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix9146 = some suffix9146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9146
  | decide +kernel

theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix9146 = some suffix9149 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_9 ([0, 2723811367414579470, 2390430645544936390] ++ tail) = some tail from by
      intro tail
      rfl) suffix9149
  | decide +kernel

theorem ok_root_3_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_10.l suffix9150 = some suffix9151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_10.l ([2966944724086759430] ++ tail) = some tail from by
      intro tail
      rfl) suffix9151
  | decide +kernel

theorem ok_root_3_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_10.r suffix9151 = some suffix9152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_10.r ([2939782904007852038] ++ tail) = some tail from by
      intro tail
      rfl) suffix9152
  | decide +kernel

theorem ok_root_3_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_10.l suffix9152 = some suffix9153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_10.l ([2949123290027376814] ++ tail) = some tail from by
      intro tail
      rfl) suffix9153
  | decide +kernel

theorem ok_root_3_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_10.r suffix9153 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_10.r ([3003158161690984454] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_3_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_10.l suffix9154 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_3_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_10.r suffix9154 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_3_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_10.l suffix9154 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_3_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_10.r suffix9154 = some suffix9154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9154
  | decide +kernel

theorem ok_root_3_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_10.l suffix9154 = some suffix9155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_10.l ([3012147296556605614] ++ tail) = some tail from by
      intro tail
      rfl) suffix9155
  | decide +kernel

theorem ok_root_3_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_10.r suffix9155 = some suffix9156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_10.r ([3156069451555020806] ++ tail) = some tail from by
      intro tail
      rfl) suffix9156
  | decide +kernel

theorem ok_root_3_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_10.l suffix9156 = some suffix9157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_10.l ([2786773800931730294] ++ tail) = some tail from by
      intro tail
      rfl) suffix9157
  | decide +kernel

theorem ok_root_3_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_10.r suffix9157 = some suffix9171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_10.r ([0, 13, 3011971374561526614, 3066023366191727062, 3381213767607451790, 2822864170585064246, 3066040958386004558, 13, 3201113762776506726, 3011848229326406454, 3371982268131238494, 13, 3047850638158291958, 3137940222749475542] ++ tail) = some tail from by
      intro tail
      rfl) suffix9171
  | decide +kernel

theorem ok_root_3_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_10.l suffix9171 = some suffix9171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9171
  | decide +kernel

theorem ok_root_3_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_10.r suffix9171 = some suffix9171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9171
  | decide +kernel

theorem ok_root_3_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_10.l suffix9171 = some suffix9171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9171
  | decide +kernel

theorem ok_root_3_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_10.r suffix9171 = some suffix9172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_10.r ([3129056168646336998] ++ tail) = some tail from by
      intro tail
      rfl) suffix9172
  | decide +kernel

theorem ok_root_3_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_10.l suffix9172 = some suffix9173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_10.l ([2849618552571871238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9173
  | decide +kernel

theorem ok_root_3_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_10.r suffix9173 = some suffix9174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_10.r ([2876429572095074310] ++ tail) = some tail from by
      intro tail
      rfl) suffix9174
  | decide +kernel

theorem ok_root_3_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_10.l suffix9174 = some suffix9175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_10.l ([2750895018530816006] ++ tail) = some tail from by
      intro tail
      rfl) suffix9175
  | decide +kernel

theorem ok_root_3_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_10.r suffix9175 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_10.r ([0, 3047939500013518854, 3102052523715682310, 3227841524199620614, 2895229627698978910, 3093115787451211782, 3219023114577756166, 3002806703951437830, 1, 2715068565252485126, 2948807801867317254] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_3_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_10.l suffix9186 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_3_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_10.r suffix9186 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_3_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_10.l suffix9186 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_3_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_10.r suffix9186 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_3_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_10.l suffix9186 = some suffix9187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_10.l ([2885818281009717254] ++ tail) = some tail from by
      intro tail
      rfl) suffix9187
  | decide +kernel

theorem ok_root_3_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_10.r suffix9187 = some suffix9198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_10.r ([0, 3272965009397448710, 3452678483990913030, 3399056642420514910, 3763259389384171526, 3209677592251383814, 1, 3461492212241154054, 3362782009803595782, 3726817832695554054, 3299802035119759366] ++ tail) = some tail from by
      intro tail
      rfl) suffix9198
  | decide +kernel

theorem ok_root_3_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_10.l suffix9198 = some suffix9212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_10.l ([0, 2867926555180040662, 2579757751553606454, 13, 2777749009549697846, 13, 13, 2814041689267560590, 2372847255245734494, 2489615390379459414, 2696798565449761358, 2264602534635783158, 2912909774878957926, 2633748170515645142] ++ tail) = some tail from by
      intro tail
      rfl) suffix9212
  | decide +kernel

theorem ok_root_3_7_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix9213 = some suffix9214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l ([3120128134371557502] ++ tail) = some tail from by
      intro tail
      rfl) suffix9214
  | decide +kernel

theorem ok_root_3_7_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix9214 = some suffix9215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r ([3389979512122515462] ++ tail) = some tail from by
      intro tail
      rfl) suffix9215
  | decide +kernel

theorem ok_root_3_7_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix9215 = some suffix9216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l ([2768952916385088062] ++ tail) = some tail from by
      intro tail
      rfl) suffix9216
  | decide +kernel

theorem ok_root_3_7_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix9216 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r ([0, 3120057765467971958, 79, 79, 79, 3255130569925476542, 79, 79, 79, 3056928205956407918, 79, 39, 39, 3183011403311702438, 79, 79, 79, 3183196121060040774, 3408064167443087366, 79, 79, 3291150699545452550, 3434980332308168710, 79, 79, 39, 39, 39, 39, 3255112977747845286, 3511585223243235334, 79, 79] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_3_7_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix9249 = some suffix9250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l ([3219154601104941062] ++ tail) = some tail from by
      intro tail
      rfl) suffix9250
  | decide +kernel

theorem ok_root_3_7_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix9250 = some suffix9251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r ([3344943558689529862] ++ tail) = some tail from by
      intro tail
      rfl) suffix9251
  | decide +kernel

theorem ok_root_3_7_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix9251 = some suffix9252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l ([3021048942426833230] ++ tail) = some tail from by
      intro tail
      rfl) suffix9252
  | decide +kernel

theorem ok_root_3_7_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix9252 = some suffix9253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r ([3309209027143835654] ++ tail) = some tail from by
      intro tail
      rfl) suffix9253
  | decide +kernel

theorem ok_root_3_7_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix9253 = some suffix9254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l ([3047894618573529662] ++ tail) = some tail from by
      intro tail
      rfl) suffix9254
  | decide +kernel

theorem ok_root_3_7_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix9254 = some suffix9255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r ([3628581893884387462] ++ tail) = some tail from by
      intro tail
      rfl) suffix9255
  | decide +kernel

theorem ok_root_3_7_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix9255 = some suffix9256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l ([2687729793535132638] ++ tail) = some tail from by
      intro tail
      rfl) suffix9256
  | decide +kernel

theorem ok_root_3_7_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix9256 = some suffix9289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 3137913834478920310, 3407984676712055238, 79, 79, 39, 39, 39, 39, 3119824669270811446, 3398871924483375798, 13, 79, 39, 39, 39, 39, 3200981821398000038, 3565584275357622422, 39, 39, 39, 39, 39, 39, 3164869461620908686, 3556436338790359478, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix9289
  | decide +kernel

theorem ok_root_3_7_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix9289 = some suffix9290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l ([3156007397809054030] ++ tail) = some tail from by
      intro tail
      rfl) suffix9290
  | decide +kernel

theorem ok_root_3_7_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix9290 = some suffix9291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r ([3520601141541453830] ++ tail) = some tail from by
      intro tail
      rfl) suffix9291
  | decide +kernel

theorem ok_root_3_7_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix9291 = some suffix9292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l ([2912848202193986230] ++ tail) = some tail from by
      intro tail
      rfl) suffix9292
  | decide +kernel

theorem ok_root_3_7_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix9292 = some suffix9293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r ([3255016220866912662] ++ tail) = some tail from by
      intro tail
      rfl) suffix9293
  | decide +kernel

theorem ok_root_3_7_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix9293 = some suffix9294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l ([3038940633515360262] ++ tail) = some tail from by
      intro tail
      rfl) suffix9294
  | decide +kernel

theorem ok_root_3_7_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix9294 = some suffix9295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r ([3317605923923296262] ++ tail) = some tail from by
      intro tail
      rfl) suffix9295
  | decide +kernel

theorem ok_root_3_7_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix9295 = some suffix9296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l ([2643177581996822662] ++ tail) = some tail from by
      intro tail
      rfl) suffix9296
  | decide +kernel

theorem ok_root_3_7_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix9296 = some suffix9329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r ([0, 3120058142909722630, 3326815153935224838, 2823268884687491078, 3066006374307926022, 3218979108158541830, 3380787997974786054, 3048132387171184646, 79, 39, 39, 39, 39, 3264093986053173254, 3461870143186886662, 3030196878889283678, 79, 3002850692470075398, 3245583788330610694, 2625049511843311622, 2912752710522179590, 3146820753776996358, 3317597290452226054, 2921961675034161158, 3128736273908830214, 3038967132901953542, 39, 39, 39, 3173903666729152518, 3389637116436860934, 2913077286342660102, 3164808806831353862] ++ tail) = some tail from by
      intro tail
      rfl) suffix9329
  | decide +kernel

theorem ok_root_3_7_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix9329 = some suffix9330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l ([3146912718312595462] ++ tail) = some tail from by
      intro tail
      rfl) suffix9330
  | decide +kernel

theorem ok_root_3_7_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix9330 = some suffix9331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r ([3308668968925782022] ++ tail) = some tail from by
      intro tail
      rfl) suffix9331
  | decide +kernel

theorem ok_root_3_7_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix9331 = some suffix9332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l ([3012156178092314630] ++ tail) = some tail from by
      intro tail
      rfl) suffix9332
  | decide +kernel

theorem ok_root_3_7_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix9332 = some suffix9333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r ([3218904530321166342] ++ tail) = some tail from by
      intro tail
      rfl) suffix9333
  | decide +kernel

theorem ok_root_3_7_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix9333 = some suffix9366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l ([0, 3092939410772803958, 3417071040678600774, 2840852180773790318, 3092965799035085174, 3192027398634545342, 3417044781122822150, 2984940980553916838, 3219057792475013286, 3074832653403808326, 3398924700932890950, 2813742622196564798, 1483, 3164926636116828542, 3453029469012033646, 2948841814874481254, 3182932238550016398, 3120048969366839422, 3371929817408552966, 2795948125765656998, 1483, 3201069850855223302, 3353871558592405510, 2976039334310822102, 3210041960113942534, 3074898624026190206, 1483, 2750797780429193894, 1483, 3182993811117547694, 3443934531955843078, 2921908177956790718, 1483] ++ tail) = some tail from by
      intro tail
      rfl) suffix9366
  | decide +kernel

theorem ok_root_3_7_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix9366 = some suffix9399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r ([0, 3673363180939853830, 3961022300562235398, 1483, 3844253847948763142, 3574328072531124230, 3781063041872535558, 3475512480127336454, 3709251480799936518, 1483, 4303031800950972422, 1483, 39, 3727388681328803846, 3997077339999076358, 1483, 3934308085302583302, 1483, 3924747723599577094, 1483, 1483, 3529134107054235654, 3753839524467048454, 1483, 3664004850320867334, 1483, 1483, 1483, 1483, 1483, 3969818689731780614, 1483, 1483] ++ tail) = some tail from by
      intro tail
      rfl) suffix9399
  | decide +kernel

theorem ok_root_3_7_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix9399 = some suffix9432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l ([0, 2579766547604702022, 39, 2291685704954676250, 39, 2768864955404616310, 2966970562467619238, 2534774531733275446, 2696886526140998286, 2543658585874146330, 39, 2255568947126887658, 39, 2723758590470431542, 2921846605380895374, 13, 2642755369803727742, 2453850475820106414, 2697009671300993414, 2066743217871553462, 39, 2705946501878596038, 2949105697359491222, 2399851260698108598, 2589002444989092278, 2408700130500412334, 39, 2030600071827563698, 39, 2642808146278204086, 2885932157437280694, 2345711308272018334, 2525837701172470494] ++ tail) = some tail from by
      intro tail
      rfl) suffix9432
  | decide +kernel

theorem ok_root_3_7_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix9432 = some suffix9465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 3273100987978309758, 3592456665639469062, 39, 39, 39, 39, 39, 39, 3236953443871015326, 39, 39, 39, 39, 39, 39, 39, 3227994948996550662, 3511181315354439686, 39, 39, 39, 39, 39, 39, 1483, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix9465
  | decide +kernel

theorem ok_root_3_7_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix9465 = some suffix9466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l ([3219057869834805254] ++ tail) = some tail from by
      intro tail
      rfl) suffix9466
  | decide +kernel

theorem ok_root_3_7_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix9466 = some suffix9467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r ([3484229880611905542] ++ tail) = some tail from by
      intro tail
      rfl) suffix9467
  | decide +kernel

theorem ok_root_3_7_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix9467 = some suffix9468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l ([2894948152793440662] ++ tail) = some tail from by
      intro tail
      rfl) suffix9468
  | decide +kernel

theorem ok_root_3_7_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix9468 = some suffix9501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r ([0, 3354113081971998726, 3538396006677577734, 3129100149011136710, 79, 3363036881472102406, 3502349711894757382, 3273180152731754502, 3435006609001971718, 3336045829754151110, 3682493345175371782, 3065961793423311310, 3462080648647983262, 3417128215199440902, 3601428697752289286, 3192044990786978046, 3520618716354887686, 3281937118287433734, 3493184509047762950, 3102113932873240582, 3335848586942500870, 3299881242525208582, 3466180529256140806, 3192018945682042886, 3371815871481729030, 3354029630677811206, 1483, 3084090540953698462, 3461949084786491398, 3353959407878643718, 3556217165834010630, 3228126632903495686, 3452889229182361606] ++ tail) = some tail from by
      intro tail
      rfl) suffix9501
  | decide +kernel

theorem ok_root_3_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_10.r suffix9212 = some suffix9501 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_7.r T5_10.r suffix9213 = some suffix9501
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9214)
            · exact ok_root_3_7_10_b27_b0
            · exact ok_root_3_7_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9216)
            · exact ok_root_3_7_10_b27_b2
            · exact ok_root_3_7_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_3_7_10_b27_b4
            · exact ok_root_3_7_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
            · exact ok_root_3_7_10_b27_b6
            · exact ok_root_3_7_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9254)
            · exact ok_root_3_7_10_b27_b8
            · exact ok_root_3_7_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
            · exact ok_root_3_7_10_b27_b10
            · exact ok_root_3_7_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9290)
            · exact ok_root_3_7_10_b27_b12
            · exact ok_root_3_7_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9292)
            · exact ok_root_3_7_10_b27_b14
            · exact ok_root_3_7_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9333)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
            · exact ok_root_3_7_10_b27_b16
            · exact ok_root_3_7_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9296)
            · exact ok_root_3_7_10_b27_b18
            · exact ok_root_3_7_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9330)
            · exact ok_root_3_7_10_b27_b20
            · exact ok_root_3_7_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
            · exact ok_root_3_7_10_b27_b22
            · exact ok_root_3_7_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9366)
            · exact ok_root_3_7_10_b27_b24
            · exact ok_root_3_7_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9432)
            · exact ok_root_3_7_10_b27_b26
            · exact ok_root_3_7_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9466)
            · exact ok_root_3_7_10_b27_b28
            · exact ok_root_3_7_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9468)
            · exact ok_root_3_7_10_b27_b30
            · exact ok_root_3_7_10_b27_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
