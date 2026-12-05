import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_5_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_5.r suffix11637 = some suffix11642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_5.r ([0, 636811390237013786, 1648876969006618450, 1226211573802988534, 788285434080237866] ++ tail) = some tail from by
      intro tail
      rfl) suffix11642
  | decide +kernel

theorem ok_root_3_5_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_5.l suffix11642 = some suffix11643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_5.l ([2765216488186628130] ++ tail) = some tail from by
      intro tail
      rfl) suffix11643
  | decide +kernel

theorem ok_root_3_5_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_5.r suffix11643 = some suffix11644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_5.r ([2774222983528486786] ++ tail) = some tail from by
      intro tail
      rfl) suffix11644
  | decide +kernel

theorem ok_root_3_5_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_5.l suffix11644 = some suffix11847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_5.l ([0, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1819459480676702714, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 1059, 1059, 1059, 119, 171, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 1059, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 171, 1059, 171, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 171, 1059, 171, 171, 1059, 1059, 1059, 1059, 17, 2143718739545291178, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1783492067154982954, 2810252836814702818, 2431949850043656250, 0, 171, 171, 171, 171, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 2909331702507147866, 17, 17, 0, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 2612093877987931658, 17, 17, 0, 1059, 1059, 119, 1059, 1059, 1059, 119, 1059, 171, 171, 171, 171, 1059, 1059, 1059, 1059, 1059, 119, 1059, 119, 1059, 1059, 1059, 171, 1059, 1179949119149546346, 17, 1648323471613078274, 17, 17, 2476986824898038258, 1972583203120654746, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix11847
  | decide +kernel

theorem ok_root_3_5_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_5.r suffix11847 = some suffix11856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_5.r ([0, 1041827321662666586, 1442313273805371274, 1954849021834434418, 1631117588433990770, 2027020819053393122, 374059087039429450, 1306049840298654018, 1747402620734150954] ++ tail) = some tail from by
      intro tail
      rfl) suffix11856
  | decide +kernel

theorem ok_root_3_5_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_5.v).add T5_5.v) T1_1 T2_6 T3_3 T4_5 T5_5 suffix10091 = some suffix11856 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_3 T4_5 T5_5 suffix10092 = some suffix11856
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11066)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10486)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10109)
            · exact ok_root_3_5_5_b0
            · exact ok_root_3_5_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
            · exact ok_root_3_5_5_b2
            · exact ok_root_3_5_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10393)
            · exact ok_root_3_5_5_b4
            · exact ok_root_3_5_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
            · exact ok_root_3_5_5_b6
            · exact ok_root_3_5_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10509)
            · exact ok_root_3_5_5_b8
            · exact ok_root_3_5_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10885)
            · exact ok_root_3_5_5_b10
            · exact ok_root_3_5_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10893)
            · exact ok_root_3_5_5_b12
            · exact ok_root_3_5_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11065)
            · exact ok_root_3_5_5_b14
            · exact ok_root_3_5_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11275)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
            · exact ok_root_3_5_5_b16
            · exact ok_root_3_5_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11213)
            · exact ok_root_3_5_5_b18
            · exact ok_root_3_5_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11215)
            · exact ok_root_3_5_5_b20
            · exact ok_root_3_5_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11274)
            · exact ok_root_3_5_5_b22
            · exact ok_root_3_5_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11282)
            · exact ok_root_3_5_5_b24
            · exact ok_root_3_5_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11637)
            · exact ok_root_3_5_5_b26
            · exact ok_root_3_5_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11643)
            · exact ok_root_3_5_5_b28
            · exact ok_root_3_5_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11847)
            · exact ok_root_3_5_5_b30
            · exact ok_root_3_5_5_b31

theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix11856 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix5586 = some suffix11857 := by
  have h12 : allH [] run_root_3_5 suffix11857 = some suffix11857 := rfl
  have h11 := prepend (f := run_root_3_5) ok_root_3_5_11 h12
  have h10 := prepend (f := run_root_3_5) ok_root_3_5_10 h11
  have h9 := prepend (f := run_root_3_5) ok_root_3_5_9 h10
  have h8 := prepend (f := run_root_3_5) ok_root_3_5_8 h9
  have h7 := prepend (f := run_root_3_5) ok_root_3_5_7 h8
  have h6 := prepend (f := run_root_3_5) ok_root_3_5_6 h7
  have h5 := prepend (f := run_root_3_5) ok_root_3_5_5 h6
  have h4 := prepend (f := run_root_3_5) ok_root_3_5_4 h5
  have h3 := prepend (f := run_root_3_5) ok_root_3_5_3 h4
  have h2 := prepend (f := run_root_3_5) ok_root_3_5_2 h3
  have h1 := prepend (f := run_root_3_5) ok_root_3_5_1 h2
  have h0 := prepend (f := run_root_3_5) ok_root_3_5_0 h1
  exact h0

noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_6.v).add v.v) T1_1 T2_6 T3_3 T4_6 v

theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_6_1 : run_root_3_6 T5_1 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix11857 = some suffix11857 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11857
  | decide +kernel

theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix11857 = some suffix11859 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_3 ([0, 2416044340956941518] ++ tail) = some tail from by
      intro tail
      rfl) suffix11859
  | decide +kernel

theorem ok_root_3_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_4.l suffix11860 = some suffix11872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_4.l ([0, 2615692910710171130, 3327200650413564946, 9, 9, 2219081796507756450, 9, 2408048000910985242, 3425572452553209578, 3218670657953998250, 2822718447570183362, 3182439138479031954] ++ tail) = some tail from by
      intro tail
      rfl) suffix11872
  | decide +kernel

theorem ok_root_3_6_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l suffix11873 = some suffix11874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l ([2219824366289233058] ++ tail) = some tail from by
      intro tail
      rfl) suffix11874
  | decide +kernel

theorem ok_root_3_6_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r suffix11874 = some suffix11875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r ([1580761133071635254] ++ tail) = some tail from by
      intro tail
      rfl) suffix11875
  | decide +kernel

theorem ok_root_3_6_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l suffix11875 = some suffix11875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11875
  | decide +kernel

theorem ok_root_3_6_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r suffix11875 = some suffix11875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11875
  | decide +kernel

theorem ok_root_3_6_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l suffix11875 = some suffix11876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l ([2426734699241833874] ++ tail) = some tail from by
      intro tail
      rfl) suffix11876
  | decide +kernel

theorem ok_root_3_6_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r suffix11876 = some suffix11877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r ([1940961030343119854] ++ tail) = some tail from by
      intro tail
      rfl) suffix11877
  | decide +kernel

theorem ok_root_3_6_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l suffix11877 = some suffix11877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11877
  | decide +kernel

theorem ok_root_3_6_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r suffix11877 = some suffix11877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11877
  | decide +kernel

theorem ok_root_3_6_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l suffix11877 = some suffix11878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l ([3084480941731840470] ++ tail) = some tail from by
      intro tail
      rfl) suffix11878
  | decide +kernel

theorem ok_root_3_6_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r suffix11878 = some suffix11879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r ([2517369728095309830] ++ tail) = some tail from by
      intro tail
      rfl) suffix11879
  | decide +kernel

theorem ok_root_3_6_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l suffix11879 = some suffix11879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11879
  | decide +kernel

theorem ok_root_3_6_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r suffix11879 = some suffix11880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r ([2445330060990820358] ++ tail) = some tail from by
      intro tail
      rfl) suffix11880
  | decide +kernel

theorem ok_root_3_6_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l suffix11880 = some suffix11881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l ([3102222407954662230] ++ tail) = some tail from by
      intro tail
      rfl) suffix11881
  | decide +kernel

theorem ok_root_3_6_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r suffix11881 = some suffix11882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r ([2787629582670590070] ++ tail) = some tail from by
      intro tail
      rfl) suffix11882
  | decide +kernel

theorem ok_root_3_6_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l suffix11882 = some suffix11882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11882
  | decide +kernel

theorem ok_root_3_6_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r suffix11882 = some suffix11883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r ([2625315587369242958] ++ tail) = some tail from by
      intro tail
      rfl) suffix11883
  | decide +kernel

theorem ok_root_3_6_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l suffix11883 = some suffix11916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l ([0, 119, 119, 1895987285324829590, 1508703719371781078, 119, 119, 119, 1625797300984402934, 119, 119, 1123, 1123, 119, 119, 9, 2121193663587488438, 119, 119, 119, 999796867056997562, 119, 119, 119, 119, 119, 119, 1123, 1123, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix11916
  | decide +kernel

theorem ok_root_3_6_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r suffix11916 = some suffix11949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r ([0, 819617045199975666, 675167322628945354, 1134904572645225514, 801567479624103066, 119, 792296071425422802, 1265508953139950658, 918713829179782298, 1123, 918643400557720610, 1607782894170215142, 1202458515700749134, 119, 1035763353252787250, 1715869267938169614, 1328559296568103790, 119, 332515433393420122, 594384501988128074, 467975566180480522, 119, 119, 119, 585104314968569354, 119, 494821139223148066, 1123, 684403675254224002, 119, 119, 119, 810539623288665226] ++ tail) = some tail from by
      intro tail
      rfl) suffix11949
  | decide +kernel

theorem ok_root_3_6_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l suffix11949 = some suffix11950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l ([1652212844343494018] ++ tail) = some tail from by
      intro tail
      rfl) suffix11950
  | decide +kernel

theorem ok_root_3_6_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r suffix11950 = some suffix11951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r ([711567100480410650] ++ tail) = some tail from by
      intro tail
      rfl) suffix11951
  | decide +kernel

theorem ok_root_3_6_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l suffix11951 = some suffix11976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix11976
  | decide +kernel

theorem ok_root_3_6_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r suffix11976 = some suffix12007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r ([0, 119, 900408816296785370, 1382602534760952922, 5, 119, 5, 119, 1161890496612660290, 1823955650304439094, 1445652878189106062, 119, 1059, 9, 1562746451228570542, 119, 119, 119, 702224267676218898, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix12007
  | decide +kernel

theorem ok_root_3_6_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l suffix12007 = some suffix12008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l ([1976225520751027794] ++ tail) = some tail from by
      intro tail
      rfl) suffix12008
  | decide +kernel

theorem ok_root_3_6_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r suffix12008 = some suffix12009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r ([1355185834004354370] ++ tail) = some tail from by
      intro tail
      rfl) suffix12009
  | decide +kernel

theorem ok_root_3_6_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l suffix12009 = some suffix12042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l ([0, 1123, 1123, 1123, 1123, 119, 119, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 119, 119, 1123, 1123, 119, 119, 119, 119, 539, 539, 1123, 1123, 119, 119, 1123, 1123] ++ tail) = some tail from by
      intro tail
      rfl) suffix12042
  | decide +kernel

theorem ok_root_3_6_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r suffix12042 = some suffix12075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r ([0, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 171, 171, 1123, 1123, 1123, 171, 1123, 1123, 1123, 171, 1123, 1123, 119, 1123, 1123, 1123, 171, 171, 1123, 1123, 171, 171, 1123, 1123] ++ tail) = some tail from by
      intro tail
      rfl) suffix12075
  | decide +kernel

theorem ok_root_3_6_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l suffix12075 = some suffix12076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l ([2426770961650279206] ++ tail) = some tail from by
      intro tail
      rfl) suffix12076
  | decide +kernel

theorem ok_root_3_6_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r suffix12076 = some suffix12077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r ([1679832864196489342] ++ tail) = some tail from by
      intro tail
      rfl) suffix12077
  | decide +kernel

theorem ok_root_3_6_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l suffix12077 = some suffix12108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l ([0, 119, 119, 9, 1123, 119, 119, 9, 1123, 1123, 1123, 1123, 9, 1059, 9, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 1123, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix12108
  | decide +kernel

theorem ok_root_3_6_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r suffix12108 = some suffix12141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r ([0, 119, 1059, 1123, 1914027600095130182, 119, 1059, 2400416788936421918, 2004099575378768502, 1059, 1059, 1123, 1123, 1059, 1059, 2931718829143286038, 2508503145834909982, 119, 119, 119, 1123, 119, 119, 119, 119, 119, 171, 1123, 1123, 119, 119, 119, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix12141
  | decide +kernel

theorem ok_root_3_6_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l suffix12141 = some suffix12142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l ([2579629174132474994] ++ tail) = some tail from by
      intro tail
      rfl) suffix12142
  | decide +kernel

theorem ok_root_3_6_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r suffix12142 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r ([2093715124227560078] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_4.r suffix11872 = some suffix12143 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_3.l T4_6.l T5_4.r suffix11873 = some suffix12143
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11883)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11874)
            · exact ok_root_3_6_4_b1_b0
            · exact ok_root_3_6_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
            · exact ok_root_3_6_4_b1_b2
            · exact ok_root_3_6_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
            · exact ok_root_3_6_4_b1_b4
            · exact ok_root_3_6_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
            · exact ok_root_3_6_4_b1_b6
            · exact ok_root_3_6_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11878)
            · exact ok_root_3_6_4_b1_b8
            · exact ok_root_3_6_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11879)
            · exact ok_root_3_6_4_b1_b10
            · exact ok_root_3_6_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11881)
            · exact ok_root_3_6_4_b1_b12
            · exact ok_root_3_6_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11882)
            · exact ok_root_3_6_4_b1_b14
            · exact ok_root_3_6_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12009)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11916)
            · exact ok_root_3_6_4_b1_b16
            · exact ok_root_3_6_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11950)
            · exact ok_root_3_6_4_b1_b18
            · exact ok_root_3_6_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11976)
            · exact ok_root_3_6_4_b1_b20
            · exact ok_root_3_6_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12008)
            · exact ok_root_3_6_4_b1_b22
            · exact ok_root_3_6_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12042)
            · exact ok_root_3_6_4_b1_b24
            · exact ok_root_3_6_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12076)
            · exact ok_root_3_6_4_b1_b26
            · exact ok_root_3_6_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12108)
            · exact ok_root_3_6_4_b1_b28
            · exact ok_root_3_6_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
            · exact ok_root_3_6_4_b1_b30
            · exact ok_root_3_6_4_b1_b31

theorem ok_root_3_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_4.l suffix12143 = some suffix12143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12143
  | decide +kernel

theorem ok_root_3_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_4.r suffix12143 = some suffix12144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_4.r ([1858855398970283226] ++ tail) = some tail from by
      intro tail
      rfl) suffix12144
  | decide +kernel

theorem ok_root_3_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_4.l suffix12144 = some suffix12146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_4.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12146
  | decide +kernel

theorem ok_root_3_6_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_4.r suffix12146 = some suffix12223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_4.r ([0, 9, 2237908223010526442, 9, 2931427931008954886, 0, 119, 119, 119, 119, 119, 119, 0, 119, 119, 1059, 9, 5, 119, 119, 119, 119, 119, 119, 119, 119, 5, 1769244174809658898, 1858981099778996170, 0, 119, 1059, 9, 119, 119, 119, 119, 119, 119, 119, 119, 0, 119, 1059, 9, 2085164342817731230, 1059, 1059, 5, 1059, 1059, 2940664404207255942, 1059, 1059, 1059, 1059, 119, 119, 119, 119, 119, 119, 119, 1059, 119, 119, 119, 1059, 119, 1059, 1059, 1059, 9, 2345635013635126238, 9, 3842781963664488122, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12223
  | decide +kernel

theorem ok_root_3_6_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_4.l suffix12223 = some suffix12223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12223
  | decide +kernel

theorem ok_root_3_6_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_4.r suffix12223 = some suffix12224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_4.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12224
  | decide +kernel

theorem ok_root_3_6_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_4.l suffix12224 = some suffix12225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_4.l ([3691232053984957818] ++ tail) = some tail from by
      intro tail
      rfl) suffix12225
  | decide +kernel

theorem ok_root_3_6_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_4.r suffix12225 = some suffix12351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_4.r ([0, 3863287447850311686, 3165167096114216966, 4007429040949051486, 3354379852758548486, 1, 3637671394983960582, 0, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 171, 1123, 1123, 1123, 1123, 1123, 1123, 1123, 171, 1123, 1123, 1123, 1123, 0, 171, 171, 1123, 1123, 171, 171, 1123, 1123, 171, 171, 1123, 171, 171, 171, 1123, 1123, 171, 171, 1123, 171, 171, 171, 1123, 171, 171, 171, 171, 171, 171, 171, 1123, 171, 3453557222495862790, 2723902838691758086, 0, 1123, 1123, 1123, 4376377331813077430, 4223619750255722670, 3764472112632889550, 1123, 4556512520957358334, 1123, 1123, 1123, 1123, 4285548875835880374, 1059, 1123, 1123, 1123, 1123, 4465640084531811134, 1123, 0, 1123, 171, 1123, 1123, 1059, 1059, 3467515677196197934, 3039840370388705286, 1123, 171, 1123, 1123, 4286643619572563974, 1059, 3881574464845545478, 3444839165070475270, 171, 171, 1123, 1123, 1059, 1059, 1059, 1059, 171, 171, 1123, 171, 1059, 171, 1123, 1059, 3381217758310892022, 2958169243786969094, 4402668854992744782, 3718314478749982726, 4429514530657653246, 3943353834030956550, 3453041853138370566] ++ tail) = some tail from by
      intro tail
      rfl) suffix12351
  | decide +kernel

theorem ok_root_3_6_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_4.l suffix12351 = some suffix12351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12351
  | decide +kernel

theorem ok_root_3_6_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_4.r suffix12351 = some suffix12351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12351
  | decide +kernel

theorem ok_root_3_6_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_4.l suffix12351 = some suffix12351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12351
  | decide +kernel

theorem ok_root_3_6_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_4.r suffix12351 = some suffix12388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_4.r ([0, 3548078573907132422, 4087451952484844342, 0, 1059, 1059, 3453943245533405342, 1059, 1059, 1059, 1059, 1059, 1059, 3494422758507487238, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 1059, 3120210757487812838, 0, 1059, 1059, 1059, 3174042627740434974, 4195361976166703110] ++ tail) = some tail from by
      intro tail
      rfl) suffix12388
  | decide +kernel

theorem ok_root_3_6_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_4.l suffix12388 = some suffix12388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12388
  | decide +kernel

theorem ok_root_3_6_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_4.r suffix12388 = some suffix12388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12388
  | decide +kernel

theorem ok_root_3_6_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_4.l suffix12388 = some suffix12426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_4.l ([0, 2245259768204978858, 1461826801060735714, 1615608422922037250, 9, 1893925619417385722, 9, 3073500033925601570, 0, 3753745888099743234, 119, 3363142182370394966, 119, 119, 119, 539, 119, 1123, 13, 119, 13, 119, 119, 119, 539, 119, 2471081976033494626, 2920184132179986810, 2596971238460811050, 1739968351218879814, 600478480749833942, 664927247427570362, 996298173769134078, 1281638474724117194, 2234942098590391226, 13, 2441637090212977822, 2163860869624752562] ++ tail) = some tail from by
      intro tail
      rfl) suffix12426
  | decide +kernel

theorem ok_root_3_6_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l suffix12427 = some suffix12460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix12460
  | decide +kernel

theorem ok_root_3_6_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r suffix12460 = some suffix12491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r ([0, 119, 7847169235073266, 215677418902386426, 21, 119, 119, 119, 251477217173829514, 119, 61938893523515466, 1123, 278639801450624602, 119, 119, 119, 119, 119, 21, 119, 119, 119, 119, 119, 7249228535134762, 8142658018875338, 21, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix12491
  | decide +kernel

theorem ok_root_3_6_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l suffix12491 = some suffix12492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l ([674738559050168202] ++ tail) = some tail from by
      intro tail
      rfl) suffix12492
  | decide +kernel

theorem ok_root_3_6_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r suffix12492 = some suffix12493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r ([8196353141929794] ++ tail) = some tail from by
      intro tail
      rfl) suffix12493
  | decide +kernel

theorem ok_root_3_6_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l suffix12493 = some suffix12526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix12526
  | decide +kernel

theorem ok_root_3_6_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r suffix12526 = some suffix12559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix12559
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
