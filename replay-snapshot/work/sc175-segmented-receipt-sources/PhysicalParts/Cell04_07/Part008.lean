import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_07.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_5.l suffix9094 = some suffix9218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_5.l ([0, 2460859700602729682, 747763622498793530, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 3216176604807779594, 17, 0, 1227, 443, 1227, 5, 443, 1227, 443, 1227, 1227, 0, 443, 443, 17, 443, 443, 443, 443, 443, 1245556415816726778, 637350851558775690, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 21, 1821208387123312978, 1424149011478817998, 0, 2226962992777999890, 443, 1227, 443, 443, 2577654794847409738, 2496159370953447418, 1227, 1227, 1227, 1560755711958603874, 443, 1227, 443, 443, 1866525789654210706, 1659114208248015442, 1227, 1227, 1227, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 1677603243594086178, 1087130899221535226] ++ tail) = some tail from by
      intro tail
      rfl) suffix9218
  | decide +kernel

theorem ok_root_8_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_5.r suffix9218 = some suffix9231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_5.r ([0, 319762526369552654, 0, 443, 0, 443, 443, 0, 443, 443, 443, 443, 472885196772597062] ++ tail) = some tail from by
      intro tail
      rfl) suffix9231
  | decide +kernel

theorem ok_root_8_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_8.v).add T5_5.v) T1_4 T2_7 T3_8 T4_8 T5_5 suffix7274 = some suffix9231 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_8 T5_5 suffix7275 = some suffix9231
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7584)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7295)
            · exact ok_root_8_8_5_b0
            · exact ok_root_8_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_8_8_5_b2
            · exact ok_root_8_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7419)
            · exact ok_root_8_8_5_b4
            · exact ok_root_8_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7426)
            · exact ok_root_8_8_5_b6
            · exact ok_root_8_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_8_8_5_b8
            · exact ok_root_8_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_8_8_5_b10
            · exact ok_root_8_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_8_8_5_b12
            · exact ok_root_8_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7582)
            · exact ok_root_8_8_5_b14
            · exact ok_root_8_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
            · exact ok_root_8_8_5_b16
            · exact ok_root_8_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
            · exact ok_root_8_8_5_b18
            · exact ok_root_8_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
            · exact ok_root_8_8_5_b20
            · exact ok_root_8_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_8_8_5_b22
            · exact ok_root_8_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8040)
            · exact ok_root_8_8_5_b24
            · exact ok_root_8_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
            · exact ok_root_8_8_5_b26
            · exact ok_root_8_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8944)
            · exact ok_root_8_8_5_b28
            · exact ok_root_8_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
            · exact ok_root_8_8_5_b30
            · exact ok_root_8_8_5_b31

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix9231 = some suffix9234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([0, 1738457766727667710, 1040338732770577966] ++ tail) = some tail from by
      intro tail
      rfl) suffix9234
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix9234 = some suffix9234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9234
  | decide +kernel

theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix9234 = some suffix9234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9234
  | decide +kernel

theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix9234 = some suffix9234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9234
  | decide +kernel

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix9234 = some suffix9234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9234
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix9234 = some suffix9234 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9234
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix6725 = some suffix9234 := by
  have h12 : allH [] run_root_8_8 suffix9234 = some suffix9234 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

theorem ok_root_8_9 : run_root_8 T4_9 suffix9234 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 0, 753776249012221394, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix285 = some suffix9238 := by
  have h12 : allH [] run_root_8 suffix9238 = some suffix9238 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add v.v) T1_4 T2_7 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix9238 = some suffix9238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9238
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix9238 = some suffix9241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([3799692290401882262, 0, 3610224446610908166] ++ tail) = some tail from by
      intro tail
      rfl) suffix9241
  | decide +kernel

noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_7 T3_9 T4_7 v

theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix9241 = some suffix9241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9241
  | decide +kernel

theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix9241 = some suffix9241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9241
  | decide +kernel

theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix9241 = some suffix9241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9241
  | decide +kernel

theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix9241 = some suffix9244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_3 ([0, 3997701423590780934, 3745439018820702214] ++ tail) = some tail from by
      intro tail
      rfl) suffix9244
  | decide +kernel

theorem ok_root_9_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_4.l suffix9245 = some suffix9246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_4.l ([3664320418714669574] ++ tail) = some tail from by
      intro tail
      rfl) suffix9246
  | decide +kernel

theorem ok_root_9_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_4.r suffix9246 = some suffix9247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_4.r ([3425515289229448166] ++ tail) = some tail from by
      intro tail
      rfl) suffix9247
  | decide +kernel

theorem ok_root_9_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_4.l suffix9247 = some suffix9248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_4.l ([3835501365391888390] ++ tail) = some tail from by
      intro tail
      rfl) suffix9248
  | decide +kernel

theorem ok_root_9_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_4.r suffix9248 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_4.r ([3601190859128009150] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_9_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_4.l suffix9249 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_9_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_4.r suffix9249 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_9_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_4.l suffix9249 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_9_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_4.r suffix9249 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_9_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_4.l suffix9249 = some suffix9250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_4.l ([3862461390563651590] ++ tail) = some tail from by
      intro tail
      rfl) suffix9250
  | decide +kernel

theorem ok_root_9_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_4.r suffix9250 = some suffix9251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_4.r ([3790210102224646598] ++ tail) = some tail from by
      intro tail
      rfl) suffix9251
  | decide +kernel

theorem ok_root_9_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_4.l suffix9251 = some suffix9252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_4.l ([3637123843815010310] ++ tail) = some tail from by
      intro tail
      rfl) suffix9252
  | decide +kernel

theorem ok_root_9_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_4.r suffix9252 = some suffix9266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_4.r ([0, 1, 3717898331887939590, 3727274554783092742, 3889351012916523014, 3619100580526641158, 3736114757119447046, 1, 3673275219586486278, 3790043852496236550, 4051050089151381510, 1, 3888815387234570246, 3736053330564141062] ++ tail) = some tail from by
      intro tail
      rfl) suffix9266
  | decide +kernel

theorem ok_root_9_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_4.l suffix9266 = some suffix9266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9266
  | decide +kernel

theorem ok_root_9_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_4.r suffix9266 = some suffix9266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9266
  | decide +kernel

theorem ok_root_9_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_4.l suffix9266 = some suffix9266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9266
  | decide +kernel

theorem ok_root_9_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_4.r suffix9266 = some suffix9267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_4.r ([3574231349528268806] ++ tail) = some tail from by
      intro tail
      rfl) suffix9267
  | decide +kernel

theorem ok_root_9_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_4.l suffix9267 = some suffix9268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_4.l ([3520178842250478566] ++ tail) = some tail from by
      intro tail
      rfl) suffix9268
  | decide +kernel

theorem ok_root_9_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_4.r suffix9268 = some suffix9269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_4.r ([3209368895335728594] ++ tail) = some tail from by
      intro tail
      rfl) suffix9269
  | decide +kernel

theorem ok_root_9_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_4.l suffix9269 = some suffix9270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_4.l ([3637483538702700998] ++ tail) = some tail from by
      intro tail
      rfl) suffix9270
  | decide +kernel

theorem ok_root_9_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_4.r suffix9270 = some suffix9281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_4.r ([0, 2795609475823817550, 3434935905007358294, 3191679952595346190, 3426051945351589894, 3173815087541768622, 3245811109045801438, 2993759063293063974, 13, 2822925742394274278, 2399552193267045450] ++ tail) = some tail from by
      intro tail
      rfl) suffix9281
  | decide +kernel

theorem ok_root_9_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_4.l suffix9281 = some suffix9281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9281
  | decide +kernel

theorem ok_root_9_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_4.r suffix9281 = some suffix9281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9281
  | decide +kernel

theorem ok_root_9_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_4.l suffix9281 = some suffix9281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9281
  | decide +kernel

theorem ok_root_9_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_4.r suffix9281 = some suffix9281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9281
  | decide +kernel

theorem ok_root_9_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_4.l suffix9281 = some suffix9282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_4.l ([3853506787360764350] ++ tail) = some tail from by
      intro tail
      rfl) suffix9282
  | decide +kernel

theorem ok_root_9_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_4.r suffix9282 = some suffix9293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_4.r ([0, 3664452360395006294, 3493218817699054374, 4015530915797106694, 3997340501277090278, 3344819932095070990, 13, 3592341989974524750, 3736501158423560622, 3538202037669938250, 3538465920062915038] ++ tail) = some tail from by
      intro tail
      rfl) suffix9293
  | decide +kernel

theorem ok_root_9_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_4.l suffix9293 = some suffix9307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_4.l ([0, 3664417673861902342, 3529257286171398150, 1, 3700209354242404358, 1, 1, 3601674790096990214, 3371982910813384710, 3655358110013558790, 3682432201061027846, 3502271078644183046, 3646535096530563078, 3520373129190035462] ++ tail) = some tail from by
      intro tail
      rfl) suffix9307
  | decide +kernel

theorem ok_root_9_7_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix9308 = some suffix9309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l ([3727520476070916102] ++ tail) = some tail from by
      intro tail
      rfl) suffix9309
  | decide +kernel

theorem ok_root_9_7_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix9309 = some suffix9310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r ([3601340393069642142] ++ tail) = some tail from by
      intro tail
      rfl) suffix9310
  | decide +kernel

theorem ok_root_9_7_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix9310 = some suffix9311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l ([3547306602941198342] ++ tail) = some tail from by
      intro tail
      rfl) suffix9311
  | decide +kernel

theorem ok_root_9_7_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix9311 = some suffix9344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r ([0, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1127, 367, 1319, 1319, 1127, 1319, 1319, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix9344
  | decide +kernel

theorem ok_root_9_7_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix9344 = some suffix9345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l ([3673573908808921142] ++ tail) = some tail from by
      intro tail
      rfl) suffix9345
  | decide +kernel

theorem ok_root_9_7_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix9345 = some suffix9346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r ([3484352355832332742] ++ tail) = some tail from by
      intro tail
      rfl) suffix9346
  | decide +kernel

theorem ok_root_9_7_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix9346 = some suffix9347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l ([3574433496358432774] ++ tail) = some tail from by
      intro tail
      rfl) suffix9347
  | decide +kernel

theorem ok_root_9_7_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix9347 = some suffix9348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r ([3574494717090639950] ++ tail) = some tail from by
      intro tail
      rfl) suffix9348
  | decide +kernel

theorem ok_root_9_7_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix9348 = some suffix9349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l ([3835264300469006342] ++ tail) = some tail from by
      intro tail
      rfl) suffix9349
  | decide +kernel

theorem ok_root_9_7_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix9349 = some suffix9350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r ([4168407055686516742] ++ tail) = some tail from by
      intro tail
      rfl) suffix9350
  | decide +kernel

theorem ok_root_9_7_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix9350 = some suffix9351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l ([3673055995387637766] ++ tail) = some tail from by
      intro tail
      rfl) suffix9351
  | decide +kernel

theorem ok_root_9_7_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix9351 = some suffix9384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r ([0, 1127, 1319, 1319, 1319, 3745192368134975494, 1319, 1319, 1319, 1127, 4194866579414695942, 3861785255110307846, 1319, 1127, 4033062173435289606, 1, 3933930453948350470, 1127, 367, 1127, 367, 1127, 1127, 1127, 1319, 1127, 367, 1127, 367, 1127, 1127, 1127, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix9384
  | decide +kernel

theorem ok_root_9_7_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix9384 = some suffix9385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l ([3727423942419386374] ++ tail) = some tail from by
      intro tail
      rfl) suffix9385
  | decide +kernel

theorem ok_root_9_7_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix9385 = some suffix9386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r ([3844508384790233174] ++ tail) = some tail from by
      intro tail
      rfl) suffix9386
  | decide +kernel

theorem ok_root_9_7_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix9386 = some suffix9387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l ([3610225185312083974] ++ tail) = some tail from by
      intro tail
      rfl) suffix9387
  | decide +kernel

theorem ok_root_9_7_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix9387 = some suffix9388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r ([3727300874518695942] ++ tail) = some tail from by
      intro tail
      rfl) suffix9388
  | decide +kernel

theorem ok_root_9_7_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix9388 = some suffix9389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l ([3353985460865200542] ++ tail) = some tail from by
      intro tail
      rfl) suffix9389
  | decide +kernel

theorem ok_root_9_7_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix9389 = some suffix9390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r ([3029655919209874442] ++ tail) = some tail from by
      intro tail
      rfl) suffix9390
  | decide +kernel

theorem ok_root_9_7_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix9390 = some suffix9391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l ([3264146701853249542] ++ tail) = some tail from by
      intro tail
      rfl) suffix9391
  | decide +kernel

theorem ok_root_9_7_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix9391 = some suffix9424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r ([0, 1127, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1127, 367, 1127, 367, 1127, 1127, 1127, 1319, 1127, 1319, 1319, 1319, 1127, 1319, 1319, 1319, 1127, 367, 1127, 367, 1127, 1127, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix9424
  | decide +kernel

theorem ok_root_9_7_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix9424 = some suffix9425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l ([3353941480500646342] ++ tail) = some tail from by
      intro tail
      rfl) suffix9425
  | decide +kernel

theorem ok_root_9_7_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix9425 = some suffix9426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r ([3101704717146456982] ++ tail) = some tail from by
      intro tail
      rfl) suffix9426
  | decide +kernel

theorem ok_root_9_7_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix9426 = some suffix9427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l ([3372127402698559574] ++ tail) = some tail from by
      intro tail
      rfl) suffix9427
  | decide +kernel

theorem ok_root_9_7_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix9427 = some suffix9428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r ([3020811447584121462] ++ tail) = some tail from by
      intro tail
      rfl) suffix9428
  | decide +kernel

theorem ok_root_9_7_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix9428 = some suffix9461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l ([0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix9461
  | decide +kernel

theorem ok_root_9_7_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix9461 = some suffix9494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 1127, 1127, 1127, 1127, 1127, 367, 367, 367, 1127, 1127, 1127, 1127, 1127, 367, 367, 367, 1127, 1127, 1127, 1127, 1127, 367, 367, 367, 1127, 1127, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix9494
  | decide +kernel

theorem ok_root_9_7_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix9494 = some suffix9527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l ([0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix9527
  | decide +kernel

theorem ok_root_9_7_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix9527 = some suffix9560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r ([0, 367, 367, 1127, 367, 1127, 1127, 1127, 1127, 367, 367, 1127, 367, 1127, 1127, 1127, 1127, 367, 367, 1127, 367, 1127, 1127, 1127, 1127, 367, 367, 571, 367, 1127, 367, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix9560
  | decide +kernel

theorem ok_root_9_7_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix9560 = some suffix9561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l ([3655647471229571150] ++ tail) = some tail from by
      intro tail
      rfl) suffix9561
  | decide +kernel

theorem ok_root_9_7_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix9561 = some suffix9562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r ([3416868730295673462] ++ tail) = some tail from by
      intro tail
      rfl) suffix9562
  | decide +kernel

theorem ok_root_9_7_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix9562 = some suffix9563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l ([3502472736535719942] ++ tail) = some tail from by
      intro tail
      rfl) suffix9563
  | decide +kernel

theorem ok_root_9_7_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix9563 = some suffix9596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r ([0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 3362957476116717886, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix9596
  | decide +kernel

theorem ok_root_9_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_4.r suffix9307 = some suffix9596 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_7.r T5_4.r suffix9308 = some suffix9596
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9309)
            · exact ok_root_9_7_4_b27_b0
            · exact ok_root_9_7_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
            · exact ok_root_9_7_4_b27_b2
            · exact ok_root_9_7_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9345)
            · exact ok_root_9_7_4_b27_b4
            · exact ok_root_9_7_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
            · exact ok_root_9_7_4_b27_b6
            · exact ok_root_9_7_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9349)
            · exact ok_root_9_7_4_b27_b8
            · exact ok_root_9_7_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_9_7_4_b27_b10
            · exact ok_root_9_7_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9385)
            · exact ok_root_9_7_4_b27_b12
            · exact ok_root_9_7_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
            · exact ok_root_9_7_4_b27_b14
            · exact ok_root_9_7_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9428)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9424)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
            · exact ok_root_9_7_4_b27_b16
            · exact ok_root_9_7_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9391)
            · exact ok_root_9_7_4_b27_b18
            · exact ok_root_9_7_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9425)
            · exact ok_root_9_7_4_b27_b20
            · exact ok_root_9_7_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9427)
            · exact ok_root_9_7_4_b27_b22
            · exact ok_root_9_7_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9461)
            · exact ok_root_9_7_4_b27_b24
            · exact ok_root_9_7_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9527)
            · exact ok_root_9_7_4_b27_b26
            · exact ok_root_9_7_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9561)
            · exact ok_root_9_7_4_b27_b28
            · exact ok_root_9_7_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9563)
            · exact ok_root_9_7_4_b27_b30
            · exact ok_root_9_7_4_b27_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
